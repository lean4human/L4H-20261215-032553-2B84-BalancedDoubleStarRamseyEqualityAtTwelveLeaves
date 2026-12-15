import Mathlib
import Target

private def Twelve.color (x y : Fin 26) : Fin 3 :=
  let difference := (y.val + 26 - x.val) % 26
  match min difference (26 - difference) with
  | 1 | 5 | 6 | 8 => 0
  | 4 | 7 | 11 | 12 | 13 => 1
  | _ => 2

private theorem Twelve.color_symm : ∀ x y : Fin 26, color y x = color x y := by
  decide +kernel

private def Twelve.labeling : SimpleGraph.TopEdgeLabeling (Fin 26) (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ => color x y) fun x y _ => color_symm x y

private theorem Twelve.label_adj (omitted : Fin 3) (x y : Fin 26) :
    (labeling.labelGraph omitted).Adj x y ↔ x ≠ y ∧ color x y = omitted := by
  rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
  change (∃ h : (⊤ : SimpleGraph (Fin 26)).Adj x y, labeling.get x y h = omitted) ↔ _
  simp [labeling, SimpleGraph.EdgeLabeling.get_mk, SimpleGraph.top_adj]

private theorem Twelve.pair_obstruction :
    ∀ (omitted : Fin 3) (x y : Fin 26), x ≠ y →
      color x y = omitted ∨
        ∃ z : Fin 26, x ≠ z ∧ y ≠ z ∧ color x z = omitted ∧ color y z = omitted := by
  decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claimed
  obtain ⟨omitted, f, centerEdge, leftEdges, rightEdges⟩ := claimed Twelve.labeling
  let left := f (.inl false)
  let right := f (.inl true)
  have distinct : left ≠ right := (SimpleGraph.compl_adj _ _ _).mp centerEdge |>.1
  have noCenter := (SimpleGraph.compl_adj _ _ _).mp centerEdge |>.2
  rcases Twelve.pair_obstruction omitted left right distinct with direct | ⟨z, hl, hr, zl, zr⟩
  · exact noCenter ((Twelve.label_adj _ _ _).2 ⟨distinct, direct⟩)
  · have surjective : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, by simp⟩).surjective
    obtain ⟨v, rfl⟩ := surjective z
    rcases v with (center | (i | i))
    · cases center
      · exact hl rfl
      · exact hr rfl
    · exact ((SimpleGraph.compl_adj _ _ _).mp (leftEdges i)).2
        ((Twelve.label_adj _ _ _).2 ⟨hl, zl⟩)
    · exact ((SimpleGraph.compl_adj _ _ _).mp (rightEdges i)).2
        ((Twelve.label_adj _ _ _).2 ⟨hr, zr⟩)

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.Section

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **Rigidity of a compatible automorphism.** A forgotten-first-mark contraction of
genus-zero prestable maps has no nontrivial automorphism of the source over the target which
fixes all the markings. -/
theorem hom_eq_id_of_isForgottenMarkFiberContraction
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (e : F.curve.total ≅ F.curve.total)
    (her : e.hom ≫ r = r) (hem : ∀ i, F.curve.marking i ≫ e.hom = F.curve.marking i) :
    e.hom = 𝟙 _ := by
  have hmcl : IsClosedImmersion (F.curve.marking 0) := by
    haveI : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
    have hcomp : IsClosedImmersion (F.curve.marking 0 ≫ F.curve.toBase) := by
      rw [F.curve.marking_comp_toBase 0]
      infer_instance
    exact IsClosedImmersion.of_comp (F.curve.marking 0) F.curve.toBase
  let Um : F.curve.total.Opens :=
    ⟨(Set.range (F.curve.marking 0))ᶜ,
      hmcl.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0) := fun _ => Iff.rfl
  have hloc : (⊤ : F.curve.total.Opens).ι ≫ e.hom =
      (⊤ : F.curve.total.Opens).ι := by
    refine hom_eq_of_locally_eq ((⊤ : F.curve.total.Opens).ι ≫ e.hom)
      (⊤ : F.curve.total.Opens).ι ?_
    intro x hx
    obtain ⟨W, hxW, hW⟩ :=
      exists_open_eq_of_autom hfib hF hG e her hem Um hUm (r x)
    refine ⟨r ⁻¹ᵁ W, le_top, hxW, ?_⟩
    have hι : F.curve.total.homOfLE (le_top : r ⁻¹ᵁ W ≤ ⊤) ≫
        (⊤ : F.curve.total.Opens).ι = (r ⁻¹ᵁ W).ι :=
      F.curve.total.homOfLE_ι _
    calc
      F.curve.total.homOfLE (le_top : r ⁻¹ᵁ W ≤ ⊤) ≫
          ((⊤ : F.curve.total.Opens).ι ≫ e.hom)
          = (F.curve.total.homOfLE (le_top : r ⁻¹ᵁ W ≤ ⊤) ≫
              (⊤ : F.curve.total.Opens).ι) ≫ e.hom := by rw [Category.assoc]
      _ = (r ⁻¹ᵁ W).ι ≫ e.hom := by rw [hι]
      _ = (r ⁻¹ᵁ W).ι := hW
      _ = F.curve.total.homOfLE (le_top : r ⁻¹ᵁ W ≤ ⊤) ≫
            (⊤ : F.curve.total.Opens).ι := hι.symm
  have hmain : (⊤ : F.curve.total.Opens).ι ≫ e.hom =
      (⊤ : F.curve.total.Opens).ι ≫ 𝟙 F.curve.total := by
    simpa using hloc
  haveI : IsIso (⊤ : F.curve.total.Opens).ι :=
    AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top
      (⊤ : F.curve.total.Opens).ι (Scheme.Opens.opensRange_ι _)
  exact (cancel_epi (⊤ : F.curve.total.Opens).ι).mp hmain

end HodgeAtoms


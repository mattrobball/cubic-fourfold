module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Lift the restrictions of equations to the new ideal sheaf with their
prescribed conormal classes, along a commuting square of closed immersions. -/
theorem coneSpecialization_shrinkLifts {U U' P P' : Scheme.{0}} [IsAffine P] [IsAffine P']
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (comm : i' ≫ q = h ≫ i) {σ : Type} (v : σ → Γ(i.ker.sheaf, ⊤))
    (w : σ → Γ(i.conormal.obj, ⊤))
    (hw : ∀ k, w k = Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
      (i.pullbackSections i.ker.sheaf ⊤ (v k))) :
    ∃ v' : σ → Γ(i'.ker.sheaf, ⊤),
      (∀ k, i'.ker.sheafι.app ⊤ (v' k) = q.appTop (i.ker.sheafι.app ⊤ (v k))) ∧
      ∀ k, Scheme.Modules.Hom.app (conormalSquareMap comm) ⊤
        (h.pullbackSections i.conormal.obj ⊤ (w k)) =
        Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv ⊤
          (i'.pullbackSections i'.ker.sheaf ⊤ (v' k)) := by
  have mem {A B : Scheme.{0}} [IsAffine B] (f : A ⟶ B) [AlgebraicGeometry.IsClosedImmersion f] (x : Γ(B, ⊤)) :
      (∃ v, f.ker.sheafι.app ⊤ v = x) ↔ f.appTop x = 0 := by
    change x ∈ Set.range (f.ker.sheafι.app ⊤) ↔ x ∈ RingHom.ker f.appTop.hom
    rw [f.ker.range_sheafι_app, f.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top B⟩,
      f.ker_appTop_eq_ideal_ker]
    rfl
  have lift (k : σ) : ∃ t, i'.ker.sheafι.app ⊤ t = q.appTop (i.ker.sheafι.app ⊤ (v k)) := by
    apply (mem i' _).mpr
    have he := (mem i _).mp ⟨v k,rfl⟩
    change (i' ≫ q).appTop _ = 0
    rw [comm, Scheme.Hom.comp_appTop]
    exact (congrArg h.appTop.hom he).trans (map_zero h.appTop.hom)
  choose t ht using lift
  refine ⟨t,ht,fun k => ?_⟩
  rw [hw]
  have e := conormalSquareMap_app_class comm ⊤ (q ⁻¹ᵁ ⊤) le_rfl (v k) (t k)
    (by rw [Scheme.Hom.appLE_eq_app]; exact ht k) le_rfl
  exact e.trans (congrArg (Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv ⊤)
    (i'.pullbackSectionsLE_self i'.ker.sheaf ⊤ (t k)))
end HodgeAtoms.Stack

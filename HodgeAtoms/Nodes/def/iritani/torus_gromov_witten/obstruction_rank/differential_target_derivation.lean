module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsEtaleLocalization
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import StacksFrontier.CategoryTheory.Sites.Modules.Differentials
import StacksFrontier.CategoryTheory.Sites.Modules.DifferentialsSheafification
import StacksFrontier.CategoryTheory.Sites.Modules.Localization.Differentials

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w

/-- Changing the target of a ring-sheaf morphism by an isomorphism, with restriction of scalars
along the inverse, preserves its sheaf of relative differentials. -/
theorem sheafDifferentialPair_targetIso_derivation
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {S R R' : Sheaf J CommRingCat.{w}} (g : S ⟶ R) (c : R ≅ R') :
    ∃ e : (SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).map c.inv)).obj
      (sheafDifferentialPair g).1 ≅
      (sheafDifferentialPair (g ≫ c.hom)).1,
      ∀ (X : Cᵒᵖ) (x : R.obj.obj X),
        e.hom.val.app X ((sheafDifferentialPair g).2.d x) =
          (sheafDifferentialPair (g ≫ c.hom)).2.d (c.hom.hom.app X x) := by
  let hcorep : ∀ {A B : Sheaf J CommRingCat.{w}} (α : A ⟶ B),
      (Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor A B α).CorepresentableBy
        (sheafDifferentialPair α).1 := by
    intro A B α
    refine Stacks.AlgebraicGeometry.SheafOfModules.universalDerivationCorepresentableBy A B α
      (sheafDifferentialPair α).2 (fun F D => ?_)
    obtain ⟨f, hf⟩ := (sheafDifferentialPair_universal α F).2 D
    exact ⟨f, hf, fun f' hf' =>
      (sheafDifferentialPair_universal α F).1 (hf'.trans hf.symm)⟩
  let FC := sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})
  let σ : FC.obj R' ⟶ FC.obj R := FC.map c.inv
  let τ : FC.obj R ⟶ FC.obj R' := FC.map c.hom
  have hτσ : τ ≫ σ = 𝟙 (FC.obj R) := by
    change FC.map c.hom ≫ FC.map c.inv = 𝟙 _
    rw [← FC.map_comp, c.hom_inv_id, FC.map_id]
  have : IsIso τ := inferInstanceAs (IsIso (FC.mapIso c).hom)
  let eRT := (Stacks.SheafOfModules.RestrictScalars.compIso σ τ hτσ).app
    (sheafDifferentialPair g).1
  let h1 : (Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor S R g).CorepresentableBy
      ((SheafOfModules.restrictScalars τ).obj
        ((SheafOfModules.restrictScalars σ).obj (sheafDifferentialPair g).1)) :=
    (hcorep g).ofIsoObj eRT
  let h2 : ((SheafOfModules.restrictScalars τ) ⋙
        Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor S R g).CorepresentableBy
      ((SheafOfModules.restrictScalars σ).obj (sheafDifferentialPair g).1) :=
    (Stacks.CategoryTheory.Functor.CorepresentableBy.compFullyFaithful h1)
      (Stacks.SheafOfModules.fullyFaithfulRestrictScalarsOfIsIso τ)
  have hg : g ≫ c.hom = (Iso.refl S).hom ≫ (g ≫ c.hom) := (Category.id_comp _).symm
  let eDeriv : (SheafOfModules.restrictScalars τ ⋙
        Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor S R g) ≅
      Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor S R' (g ≫ c.hom) :=
    NatIso.ofComponents
      (fun M => (Stacks.AlgebraicGeometry.SheafOfModules.derivationEquivOfRingDataIso
        (Iso.refl S) c hg M).toIso)
      (fun _ => rfl)
  let e := Stacks.AlgebraicGeometry.SheafOfModules.corepresentableByIso (h2.ofIso eDeriv)
    (hcorep (g ≫ c.hom))
  refine ⟨e, ?_⟩
  intro X x
  have h : h2.homEquiv e.hom = (eDeriv.inv.app _)
      ((hcorep (g ≫ c.hom)).homEquiv (𝟙 _)) := by
    exact h2.homEquiv.apply_symm_apply _
  exact congrArg (fun D : PresheafOfModulesOfCommRing.Derivation'
      ((SheafOfModules.restrictScalars τ).obj
        (sheafDifferentialPair (g ≫ c.hom)).1).val g.hom => D.d x) h

end HodgeAtoms.Stack

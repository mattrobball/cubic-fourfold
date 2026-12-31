module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.sheafComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.affineUnitSheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitNatural.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pushforward derivedPushforwardCompIso derivedAdjunction)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n


set_option quotPrecheck false in
local notation "η[" f ", " M "]" =>
  ((DerivedCategory.Q (C := Scheme.Modules _)).map
    (((HomologicalComplex.singleMapHomologicalComplex (pushforward f)
      (ComplexShape.up ℤ) (-1 : ℤ)).app M).inv) ≫
    (Scheme.Modules.rightDerivedPushforwardUnit f).app
      ((CochainComplex.singleFunctor (Scheme.Modules _) (-1 : ℤ)).obj M))

/-- For ring maps `φ : A → B`, `ψ : B → B₀` and `A → B'` with an isomorphism `B₀ → B'` over `A`, the
comparison of the sheaf of `B'` with its derived direct image is the composite of the two comparisons
for `ψ` and `φ`. -/
theorem affineDirectImageUnit_comp {A B B₀ B' : Type u} [CommRing A] [CommRing B] [CommRing B₀]
    [CommRing B'] (φ : A →+* B) (ψ : B →+* B₀) (χ : A →+* B') (e : B₀ ≃+* B')
    (he : (e : B₀ →+* B').comp (ψ.comp φ) = χ)
    (β : (ModuleCat.restrictScalars χ).obj (ModuleCat.of B' (ULift.{u} B')) ⟶
      (ModuleCat.restrictScalars φ).obj ((ModuleCat.restrictScalars ψ).obj
        (ModuleCat.of B₀ (ULift.{u} B₀))))
    (hβ : ∀ x : B', β.hom (ULift.up x : ULift.{u} B') = (ULift.up (e.symm x) : ULift.{u} B₀))
    (hw : Spec.map (CommRingCat.ofHom (e : B₀ →+* B')) ≫ Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom χ)) :
    affineDirectImageUnit χ (-1) (ModuleCat.of B' (ULift.{u} B')) =
      (D[Spec (CommRingCat.of A), -1]).map ((tilde.functor (CommRingCat.of A)).map β) ≫
        affineDirectImageUnit φ (-1) _ ≫
        R[Spec.map (CommRingCat.ofHom φ)].map (affineDirectImageUnit ψ (-1) _) ≫
        (derivedPushforwardCompIso _ (Spec.map (CommRingCat.ofHom ψ))
          (Spec.map (CommRingCat.ofHom φ)) rfl).inv.app _ ≫
        directImageReindex (Spec.map (CommRingCat.ofHom (e : B₀ →+* B'))) _ _ hw := by
  let p := Spec.map (CommRingCat.ofHom φ)
  let i := Spec.map (CommRingCat.ofHom ψ)
  let w := Spec.map (CommRingCat.ofHom (e : B₀ →+* B'))
  let j := i ≫ p
  let j' := Spec.map (CommRingCat.ofHom χ)
  let M₀ := ModuleCat.of B₀ (ULift.{u} B₀)
  let M' := ModuleCat.of B' (ULift.{u} B')
  let N' := (tilde.functor (CommRingCat.of B')).obj M'
  let a := (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom ψ) M₀).hom
  let c := affineUnitSheaf e
  have hsheaf := tildeRestrictScalars_comp_affineUnitSheaf φ ψ χ e he β hβ hw
  dsimp only at hsheaf
  simp only [pushforwardCompMap_apply, pushforwardCongrHom_apply] at hsheaf
  have hnat : (pushforward p).map ((pushforward i).map c) ≫
      (Scheme.Modules.pushforwardComp i p).hom.app ((pushforward w).obj N') =
      (Scheme.Modules.pushforwardComp i p).hom.app ((tilde.functor (CommRingCat.of B₀)).obj M₀) ≫ (pushforward j).map c :=
    (Scheme.Modules.pushforwardComp i p).hom.naturality c
  let MB := (ModuleCat.restrictScalars ψ).obj M₀
  let A₁ := (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) MB).hom
  let N₀ := (tilde.functor (CommRingCat.of B₀)).obj M₀
  have hs : (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom χ) M').hom =
      (tilde.functor (CommRingCat.of A)).map β ≫ A₁ ≫
      ((pushforward p).map a ≫ (Scheme.Modules.pushforwardComp i p).hom.app N₀) ≫
      ((pushforward j).map c ≫ (Scheme.Modules.pushforwardComp w j).hom.app N' ≫
        (Scheme.Modules.pushforwardCongr hw).hom.app N') := by
    erw [reassoc_of% hnat] at hsheaf
    erw [Category.assoc ((pushforward p).map a)]
    exact hsheaf.trans (by erw [Category.assoc ((Scheme.Modules.pushforwardComp i p).hom.app N₀) ((pushforward j).map c)]; rfl)
  have h₁ := singlePushforwardUnit_pair i p j rfl a
  have h₂ := singlePushforwardUnit_pair w j j' hw c
  have hcongr : (Scheme.Modules.pushforwardCongr (rfl : i ≫ p = i ≫ p)).hom.app ((tilde.functor (CommRingCat.of B₀)).obj M₀) =
      𝟙 _ := by rfl
  erw [hcongr, Category.comp_id] at h₁
  have hre := directImageReindex_affineUnitSheaf e j j' hw
  dsimp only at hre
  erw [affineDirectImageUnit_eq, hs, affineDirectImageUnit_eq, affineDirectImageUnit_eq, hre]
  let H := D[Spec (CommRingCat.of A), -1]
  erw [H.map_comp, H.map_comp A₁, H.map_comp ((pushforward p).map a ≫ _),
    Category.assoc, Category.assoc, Category.assoc, h₂, ← Category.assoc (H.map ((pushforward p).map a ≫ _)), h₁]
  erw [Category.assoc (H.map A₁), Category.assoc _ (R[p].map _ ≫ _), Category.assoc (R[p].map _)]; rfl

end HodgeAtoms

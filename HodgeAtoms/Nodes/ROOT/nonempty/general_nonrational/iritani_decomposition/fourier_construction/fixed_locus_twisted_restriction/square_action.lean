module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_at_square.api

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "CellA[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])


/-- The base change identity holds on the specified pasted square itself. -/
theorem bigJFixed_square_action {X M Y T Z W : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X M} {q : StackInGroupoids.Hom Y T}
    {l k : StackInGroupoids.Hom Y X} {b a : StackInGroupoids.Hom T M}
    {j : StackInGroupoids.Hom W T} {r : StackInGroupoids.Hom Z W}
    {θ : StackInGroupoids.Hom Z X} {τ : StackInGroupoids.Hom W M}
    (sp : Square[Y.toSchPseudofunctor; l, q; f, b])
    (sa : Square[Y.toSchPseudofunctor; k, q; f, a])
    (outer : Square[Z.toSchPseudofunctor; θ, r; f, τ])
    (ep : CellA[W,M;j.vcomp b,τ]) (ea : CellA[W,M;j.vcomp a,τ])
    {i : StackInGroupoids.Hom Z Y} (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (e : CellA[Z,X;i.vcomp l,θ]) {k₀ : StackInGroupoids.Hom Z Z}
    (sq₀ : Square[Z.toSchPseudofunctor; k₀, r; r, Pseudofunctor.StrongTrans.id W.toSchPseudofunctor])
    (outer₂ : Square[Z.toSchPseudofunctor; k₀.vcomp θ, r; f, τ]) (e₂ : CellA[Z,X;i.vcomp k,k₀.vcomp θ])
    (hp : IsNodalSquarePaste sp sq₂ outer e ep)
    (ha : IsNodalSquarePaste sa sq₂ outer₂ e₂ ea)
    (h₀ : IsNodalSquarePaste outer sq₀ outer₂ (Iso.refl _)
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) τ))
    (hX : IsDeligneMumford X) (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    {S : Scheme.{0}} (hU : IsDeligneMumford (schemeStack S))
    (F : StackInGroupoids.Hom X (schemeStack S)) (K : DerivedCategory (Mod[schemeStack S])) :
    let A := (dmStackDerivedPullback F hU hX).obj K
    ∀ (α : (K[k,hX,hY]).obj A ⟶ (K[l,hX,hY]).obj A)
    (s : (K[a,hM,hT]).obj ((F[f,hM,hX]).obj A) ⟶
      (K[b,hM,hT]).obj ((F[f,hM,hX]).obj A)),
    s ≫ nodalCartesianDerivedComparison sp hX hM hY hT A =
      nodalCartesianDerivedComparison sa hX hM hY hT A ≫ (F[q,hT,hY]).map α →
    let D := (F[f,hM,hX]).obj A
    let δ := dmEtaleDerivedTriangleComparison a j τ ea hT hM hW
    let ε := dmEtaleDerivedTriangleComparison b j τ ep hT hM hW
    let ξ := dmEtaleDerivedTriangleComparison k i (k₀.vcomp θ) e₂ hY hX hZ
    let η := dmEtaleDerivedTriangleComparison l i θ e hY hX hZ
    let c := dmDerivedPullbackCompIso F θ hU hX hZ
    let d := dmDerivedPullbackCompIso F (k₀.vcomp θ) hU hX hZ
    let χ := d.hom.app K ≫ ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ η.hom.app A ≫ c.inv.app K
    ∀ {P J : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
      (p m : StackInGroupoids.Hom P (schemeStack S))
      (group : StackInGroupoids.Hom P J) (point : StackInGroupoids.Hom W J)
      (t : StackInGroupoids.Hom Z P) (u : Cell(Z,schemeStack S;t.vcomp p,θ.vcomp F))
      (v : Cell(Z,schemeStack S;t.vcomp m,(k₀.vcomp θ).vcomp F))
      (β : (dmStackDerivedPullback m hU hP).obj K ⟶ (dmStackDerivedPullback p hU hP).obj K),
    Nonempty Cell(Z,J;t.vcomp group,r.vcomp point) →
    bigJFixed_target_coefficient hU hP hZ p m t u v K β χ →
    bigJFixed_curve_at_square hX hM hZ hW hU hP p m group point K β f F θ r τ k₀
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) r).symm ≪≫ (cartesianSquareCell sq₀).symm)
      ((dmStackDerivedPullback τ hM hW).obj D) (Iso.refl _)
      (δ.inv.app D ≫ (K[j,hT,hW]).map s ≫ ε.hom.app D) outer := by
  intro A α s hs D δ ε ξ η c d χ P J hP p m group point t u v β hg hχ
  refine (bigJFixed_curve_at_square_iff ..).mpr ⟨t,u,v,χ,hg,hχ,?_⟩
  have h := HodgeAtoms.bigJFixed_arm_base_change sp sa outer ep ea sq₂ e sq₀ outer₂ e₂
    hp ha h₀ hX hM hY hT hZ hW hU F K α s hs
  let w := (Bicategory.associator (B := SchPseudofunctor.{0}) k₀ θ F).symm
  have hc := bigJFixed_mapBaseChange_restriction hW hZ hZ hU r (θ.vcomp F) k₀
    (cartesianSquareCell sq₀).symm w K
  dsimp only at h ⊢
  erw [← Category.assoc _ (mapBaseChange _ _ _ _ _ _ _ _ (cartesianSquareCell sq₀).symm w K),hc] at h
  simp only [Iso.refl_hom, Category.id_comp]
  exact h

end HodgeAtoms.Stack

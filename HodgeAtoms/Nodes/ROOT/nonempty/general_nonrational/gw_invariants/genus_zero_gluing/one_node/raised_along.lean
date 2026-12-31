module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.raised_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cone_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M

/-- The pullback of a vector bundle is a vector bundle. -/
theorem isFiniteLocallyFree_dmModulePullbackObj {X Y : StackInGroupoids.{0}} (g : StackInGroupoids.Hom X Y)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) (M : Mod[Y])
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) M) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      (dmModulePullbackObj hY hX g M) := by
  have h := dmModulePullback_preserves_isFiniteLocallyFree g hY hX M hM
  rw [dmModulePullback] at h
  exact h

/-- **Raising a theory along a map to a smooth scheme.** Let `E` be an obstruction theory of `X` over
`D`, let `B = D × Y`, and let `p : X ⟶ B` have components `q` and `t`. If the differential of `t` lifts to
a map `σ` into `E`, then the cone of `σ` is the complex of an obstruction theory over `B` with the same
virtual class. -/
theorem exists_raisedAlong {K : Type} [Field K]
    {X B D : StackOver (Spec (CommRingCat.of K))} {Y : Over (Spec (CommRingCat.of K))} [Smooth Y.hom]
    {b b' : ℤ} {r₁ r₀ c : ℕ} (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension B b') (hD : SmoothAlgebraicStackOfDimension D b)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    (π : StackOver.Hom B D) (v : StackOver.Hom B (schemeOverStack Y))
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π.left)
    (sq : IsTwoCartesian v.left π.left (schemeStackMap Y.hom) D.toBase)
    (q : StackOver.Hom X D) (p : StackOver.Hom X B)
    (e : ((𝟙 X.X.toSchPseudofunctor : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ q.left :
      X.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor) ≅ p.left ≫ π.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := D.X) q.left hX.1 hD.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hD q r₁ r₀)
    (t : StackInGroupoids.Hom X.X (schemeStack Y.left))
    (et : Cell(X.X, schemeStack Y.left; p.left.vcomp v.left, t))
    (dt : Cell(X.X, schemeStack (Spec (CommRingCat.of K)); t.vcomp (schemeStackMap Y.hom),
      q.left.vcomp D.toBase))
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.hom)) (Ω : Mod[schemeStack Y.left])
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y.left).toSchPseudofunctor)) Ω)
    (φ : (deg(schemeStack Y.left,0)).obj Ω ≅ A.cotangentObject (SDM Y.left) hS)
    (hr : EtaleModuleHasRank ((SheafOfModules.restrictScalars (structureSheafComparison X.X).inv).obj
      (dmModulePullbackObj (SDM Y.left) hX.1 t Ω)) c)
    (σ : (deg(X.X,0)).obj (dmModulePullbackObj (SDM Y.left) hX.1 t Ω) ⟶ Q.obj E.resolution)
    (lift : single(t,(SDM Y.left),hX.1,0,Ω) ≫ σ ≫ E.morphism =
      (dmStackDerivedPullback t (SDM Y.left) hX.1).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y.left) hX.1 hS hD.1 (schemeStackMap Y.hom) q.left t D.toBase dt
          A E.presentation).val)
    (hd : b' = b + c) :
    ∃ (F : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
      (hF : BehrendFantechiConeWitness (E := F) hX hB p (r₁ + c) r₀)
      (x : Q.obj E.resolution ⟶ Q.obj F.resolution)
      (w : Q.obj F.resolution ⟶
        ((deg(X.X,0)).obj (dmModulePullbackObj (SDM Y.left) hX.1 t Ω))⟦(1 : ℤ)⟧),
      Triangle.mk σ x w ∈ distTriang _ ∧
      x ≫ F.morphism = E.morphism ≫ (dmDerivedPullbackIdentityIso X.X hX.1).inv.app _ ≫
        (RelativeDmCotangentDescent hX.1 hX.1 hD.1 hB.1 q.left p.left (𝟙 _) π.left e
          E.presentation F.presentation).val ∧
      rationalChowReindex (X := X.X)
        (show b' + (r₀ : ℤ) - ((r₁ + c : ℕ) : ℤ) = b + (r₀ : ℤ) - r₁ by push_cast; omega)
        (behrendFantechiVirtualClass hX hB p F hF) = behrendFantechiVirtualClass hX hD q E hE := by
  obtain ⟨P⟩ : Nonempty (RelativeDmCotangentPresentation (X := X.X) (S := B.X) p.left) :=
    ⟨RelativeDmCotangentPresentation.ofSmoothAtlas hX.1 hB.1 hB.1.nonempty_smoothAtlas.some⟩
  obtain ⟨r, hT⟩ := exists_productCotangentTriangle hX.1 hB.1 hD.1 hS Y.hom D.toBase π.left v.left sq
    q.left p.left t e et dt A E.presentation P
  have hs := singlePullbackIsIsoOfFiniteLocallyFree _ _
    (inducedEtaleRingedToposMorphism t (SDM Y.left) hX.1) _ hΩ
  let s := (dmStackDerivedPullback t (SDM Y.left) hX.1).map φ.inv ≫ single(t,(SDM Y.left),hX.1,0,Ω)
  have : IsIso s := by dsimp only [s]; infer_instance
  have hs' : s ≫ σ ≫ E.morphism = (RelativeDmCotangentDescent (SDM Y.left) hX.1 hS hD.1
      (schemeStackMap Y.hom) q.left t D.toBase dt A E.presentation).val := by
    dsimp only [s]
    rw [Category.assoc, lift, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  obtain ⟨δ, hδ⟩ := exists_triangle_of_iso_comp s hs' hT
  obtain ⟨F, hF, x, w, rfl, h₁, h₂, h₃⟩ := exists_raisedTheory hX hB hD p q π hπ e E hE P
    (dmModulePullbackObj (SDM Y.left) hX.1 t Ω)
    (isFiniteLocallyFree_dmModulePullbackObj t (SDM Y.left) hX.1 Ω hΩ) hr σ
    δ hδ hd
  exact ⟨F, hF, x, w, h₁, h₂, h₃⟩

end HodgeAtoms.Stack

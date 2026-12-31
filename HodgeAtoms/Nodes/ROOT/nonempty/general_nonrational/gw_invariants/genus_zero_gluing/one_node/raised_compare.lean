module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.raised_along

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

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

/-- **Comparing a theory over a product with a raised theory.** Let `B = D × Y`, let `E` be a theory of `X`
over `D`, and let the differential of the component `t : X ⟶ Y` lift to a map `σ` into `E`. If the complex of a
theory `C` over `B` is the cone of `σ`, then `C` and `E` have the same virtual class. -/
theorem behrendFantechiVirtualClass_eq_of_raised {K : Type} [Field K]
    {X B D : StackOver (Spec (CommRingCat.of K))} {Y : Over (Spec (CommRingCat.of K))} [Smooth Y.hom]
    {b b' : ℤ} {r₁ r₀ s₁ s₀ c : ℕ} (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension B b') (hD : SmoothAlgebraicStackOfDimension D b)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    (π : StackOver.Hom B D) (v : StackOver.Hom B (schemeOverStack Y))
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π.left)
    (sq : IsTwoCartesian v.left π.left (schemeStackMap Y.hom) D.toBase)
    (q : StackOver.Hom X D) (p : StackOver.Hom X B)
    (e : ((𝟙 X.X.toSchPseudofunctor : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ q.left :
      X.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor) ≅ p.left ≫ π.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := D.X) q.left hX.1 hD.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hD q s₁ s₀)
    (C : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (hC : BehrendFantechiConeWitness (E := C) hX hB p r₁ r₀)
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
    (cone : ∀ (F : DerivedCategory Mod[X.X]) (x : Q.obj E.resolution ⟶ F)
      (w : F ⟶ ((deg(X.X,0)).obj (dmModulePullbackObj (SDM Y.left) hX.1 t Ω))⟦(1 : ℤ)⟧),
      Triangle.mk σ x w ∈ distTriang _ → Nonempty (Q.obj C.resolution ≅ F))
    (hb : b' = b + c) (hd : b' + (r₀ : ℤ) - r₁ = b + (s₀ : ℤ) - s₁) :
    rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hB p C hC) =
      behrendFantechiVirtualClass hX hD q E hE := by
  obtain ⟨F, hF, x, w, T, -, cl⟩ := exists_raisedAlong hX hB hD hS π v hπ sq q p e E hE t et dt A Ω hΩ φ
    hr σ lift hb
  obtain ⟨m⟩ := cone _ x w T
  rw [← cl, ← behrendFantechiVirtualClass_eq_of_arrows hX hB p F C hF hC m (by push_cast; omega),
    rationalChowReindex_trans_apply]

end HodgeAtoms.Stack

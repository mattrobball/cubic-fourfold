module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_unipotent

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
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y : SmoothProjectiveComplexVariety}
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (x : StackOver.Hom Q M(F,m,β))
    {B : D[Q.X]} (b : ∀ j (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(F,m,β,i,j),s) → (B ⟶ tg(Y,hQ,complexDual K,s)))
    (H : RelativeDmCotangentPresentation Q.toBase)
    (C : BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- **The loop of the first component is the identity.** A first component obtained from a
relabelled curve over the target carries the loop of the identity cell, which is the identity
of its relative term. -/
theorem bigJFixed_series_origin_loop (h : bigJFixed_series_origin hQ A φY i x b H C) :
    C.l = 𝟙 C.G := by
  obtain ⟨k, δ, g, P, μ, ρ, u, -, -, -, U, w, ew, j, ψ, -, hm, -, -⟩ :=
    (bigJFixed_series_origin_iff ..).mp h
  obtain ⟨L, Fp, T, a, jj, -, -, hl, -⟩ := (bigJFixed_based_model_iff ..).mp hm
  have hc : ∀ {𝒞 : Type _} [Category 𝒞] {a b c : 𝒞} (α : a ≅ b) (β : b ≅ c),
      α ≪≫ Iso.refl b ≪≫ β = α ≪≫ β := fun α β => by rw [Iso.refl_trans]
  have h1 := (congrArg (fun c => bigJFixed_loop_map hQ.1 P.theory.hB P.theory.hB (𝟙 _) c L L)
    (hc _ _)).trans (bigJFixed_loop_identity hQ.1 P.theory.hB L)
  have hl' : C.l ≫ a.hom = a.hom ≫ 𝟙 _ := hl.trans (congrArg (fun z => a.hom ≫ z) h1)
  exact (cancel_mono a.hom).mp (hl'.trans ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **The first component is fixed.** On a first component obtained from a relabelled curve over
the target, with a distinguished triangle, let `v` be an operator on the domain term that
follows the loop and fixes the connecting map. Then any spectral retract for a positive iterated
square of `v - s`, where `s` is the identity, is the whole domain term. -/
theorem bigJFixed_series_origin_full (h : bigJFixed_series_origin hQ A φY i x b H C)
    (tri : Triangle.mk C.p C.t C.m ∈ distTriang D[Q.X]) (v : C.P ⟶ C.P)
    (hv : C.t ≫ v = C.l ≫ C.t) (hvm : v ≫ C.m = C.m) (s : C.P ⟶ C.P) (hs : s = 𝟙 C.P)
    (k : ℕ) (hk : k ≠ 0) {Y₀ : D[Q.X]} (T : Retract Y₀ C.P)
    (hT : bigJFixed_spectral_retract ((fun w : C.P ⟶ C.P => w ≫ w)^[k] (v - s)) T) :
    T.r ≫ T.i = 𝟙 C.P := by
  subst hs
  have hl := bigJFixed_series_origin_loop hQ A φY i x b H C h
  exact bigJFixed_spectral_unipotent C.p C.t C.m tri v
    (hv.trans ((congrArg (fun z => z ≫ C.t) hl).trans (Category.id_comp _))) hvm k hk T hT

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_split.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_spectrum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uniform_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.recovery_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ground
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ground
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_transitivity
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_theory_arrow
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)




variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    {W : StackOver base} (hQ : IsSeparatedDMFiniteType W) (x : StackOver.Hom W M(Y,k,Δ))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p))
    (J : RelativeDmCotangentPresentation M(Y,k,Δ).toBase)
    {N L : D[M(Y,k,Δ).X]}
    (r : N ⟶ (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack)) (a : N ⟶ DerivedCategory.Q.obj P.theory.pot.resolution)
    (tr : P.theory.pot.presentation.cotangentObject P.theory.hM P.theory.hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (F : FppfSliceStack base) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M(Y,k,Δ).X) (w₁ : St W.X ⟶ St (OnBase F).X)
    (c₁ : w₁ ≫ i₀ ≅ x.left) (g₁ : St W.X ⟶ St (schemeStack (Tor base 1).X.left))
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (DerivedCategory.Q.obj P.theory.pot.resolution))))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack))))
    (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅
      complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))

/-- The based piece of a marked family at one test point, with all its actions and splittings, and
with its absolute comparison map written out: it is the pulled back map of the absolute theory
followed by the cotangent descent to the reference presentation, for every filling 2-cell. -/
theorem bigJFixed_series_model_fixed
    (h : bigJFixed_series_active P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ Θ)
    (O : RelativeDmCotangentPresentation W.toBase) :
  let R := dmStackDerivedPullback x.left P.theory.hM hQ.1
  let V := DerivedCategory.Q.obj P.theory.pot.resolution
  let K₀ := J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack
  let Ux : D[W.X] := R.obj N
  let Vx : D[W.X] := R.obj V
  let Kx : D[W.X] := R.obj K₀
  let U := Us(P.p,P.q)
  let π : St U ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
  let L' := dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU
  let V' := L'.obj (complexDual K)
  let N' := (R*(π,P.theory.hM,P.theory.hU)).obj V'
  ∃ (u : Ux ⟶ Ux) (d : Vx ⟶ Vx) (t : Kx ⟶ Kx) (s : (R.obj N') ⟶ (R.obj N'))
    (ev : ∀ (j : Fin k) (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme)),
      Cell(W.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
        ((R.obj N') ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)))
    (Θx : Vx ≅ complexDual (R.obj N'))
    (D : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (R.obj N'))
    (y : D.P ⟶ D.P) (c : R.obj (L⟦(1 : ℤ)⟧) ⟶ Ux⟦(1 : ℤ)⟧) (j : R.obj (L⟦(1 : ℤ)⟧) ≅ D.P)
    (φ : Ux ⟶ O.cotangentObject hQ.1 (SDM base).isAlgebraicStack),
  (∃ i : R.obj (complexDual N') ≅ complexDual (R.obj N'),
    i.hom = dualPullback P.theory.hM hQ.1 x.left N' ∧ Θx = R.mapIso Θ ≪≫ i) ∧
  d ≫ Θx.hom = Θx.hom ≫ complexDualMap s ∧
  bigJFixed_cartesian_orbit hQ (complexDual K) pt hT act α x P μ v (R.obj N') s ev (Iso.refl _) ∧
  bigJFixed_based_model hQ A₀ φ₀ P x (Iso.refl _) v D.t D.l D.ψ O D.p D.m ∧
  complexDualMap s ≫ D.ψ = D.ψ ≫ D.l ∧
  (D.p ≫ D.l = D.p ∧ D.t ≫ y = D.l ≫ D.t ∧ y ≫ D.m = D.m) ∧
  R.map a ≫ Θx.hom ≫ D.ψ = φ ≫ D.p ∧ c ≫ φ⟦(1 : ℤ)⟧' = j.hom ≫ D.m ∧
  bigJFixed_series_split u d t y (R.map a) c j Θx D.ψ D.t ∧
  bigJFixed_series_torus P.theory.hM hQ.1 F hF i₀ x.left w₁ c₁ g₁ e₁ u ∧
  bigJFixed_series_torus P.theory.hM hQ.1 F hF i₀ x.left w₁ c₁ g₁ e₂ d ∧
  bigJFixed_series_torus P.theory.hM hQ.1 F hF i₀ x.left w₁ c₁ g₁ e₃ t ∧
  bigJFixed_series_moving u d t y (R.map a) ∧
  ∀ w : (x.left ≫ M(Y,k,Δ).toBase : St W.X ⟶ St (schemeStack base)) ≅
      W.toBase ≫ 𝟙 (St (schemeStack base)),
    φ = R.map r ≫ (RelativeDmCotangentDescent P.theory.hM hQ.1 (SDM base).isAlgebraicStack
      (SDM base).isAlgebraicStack M(Y,k,Δ).toBase W.toBase x.left (𝟙 _) w J O).val := by

  intro R V K₀ Ux Vx Kx U π L' V' N'
  obtain ⟨u,d,t,y₀,prof,equ,⟨real,pair⟩,w1,w2,w3⟩ := (bigJFixed_series_active_iff ..).mp h
  obtain ⟨s,i,hi,hs,ev,orb⟩ := (bigJFixed_section_pairing_iff ..).mp pair
  have hrec := bigJFixed_recovery_change P.theory A₀ _ φ₀ Θ ((bigJFixed_uniform_realization_iff ..).mp real).1
  let Θx : Vx ≅ complexDual (R.obj N') := R.mapIso Θ ≪≫ i
  obtain ⟨F₀,F',Z,hd,y,j,w,⟨h1,h2,h3⟩,ha,hc,hmov,hσ⟩ := bigJFixed_series_spectrum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prof Θx
  let f : St W.X ⟶ St P.B := x.left.vcomp P.p
  let b : St P.B ⟶ St (schemeStack base) := P.theory.b
  let q₀ : St W.X ⟶ St (schemeStack base) := W.toBase
  have hw : f ≫ b = q₀ := Over.w
    (@CategoryStruct.comp _ _ W.toOver M(Y,k,Δ).toOver P.base.toOver x P.map)
  let e : 𝟙 _ ≫ q₀ ≅ f ≫ b := (λ_ q₀) ≪≫ eqToIso hw.symm
  let dd : 𝟙 _ ≫ (f ≫ b) ≅ q₀ ≫ 𝟙 _ := (λ_ (f ≫ b)) ≪≫ eqToIso hw ≪≫ (ρ_ q₀).symm
  have can := bigJFixed_series_canonical hQ A₀ φ₀ P x v O F₀ F' Z hd Θ i hrec hi e dd
  have face {S G : D[W.X]} (r : Vx ⟶ S) (c : S ⟶ G) (l : G ⟶ G) (q : d ≫ r ≫ c = (r ≫ c) ≫ l) :
      complexDualMap s ≫ Θx.inv ≫ r ≫ c = (Θx.inv ≫ r ≫ c) ≫ l :=
    (bigJFixed_series_face Θx r c (Iso.refl _) c (𝟙 _) d (complexDualMap s) l rfl hs).2 q
  have q := (bigJFixed_series_equiv_iff ..).mp equ F₀
  dsimp only at q h1 h2
  rw [← bigJFixed_loop_map_eq] at q h1 h2
  have eqv := face _ _ _ q
  have dom := bigJFixed_series_domain (bigJFixed_transitivity_distinguished ..) (bigJFixed_based_triangle (hm := can) ..) _ y h1 h2 h3
  let n := bigJFixed_loop_map (X := W.X) (C := schemeStack base) (D := schemeStack base)
    (p := f ≫ b) (q := q₀) hQ.1 (SDM base).isAlgebraicStack (SDM base).isAlgebraicStack (𝟙 _) dd F' O
  have gr := bigJFixed_loop_ground hQ.1 (SDM base).isAlgebraicStack (SDM base).isAlgebraicStack
    P.theory.hB dd e (λ_ (f ≫ b)) (ρ_ b) F' O F₀
  have key {X X' G S T : D[W.X]} (φ : Ux ⟶ X) (g : X ⟶ G) (m : T ⟶ X⟦(1 : ℤ)⟧) (n : X ⟶ X')
      (p : X' ⟶ G) (c : S ⟶ Ux⟦(1 : ℤ)⟧) (j : S ≅ T) (A : Ux ⟶ G) (hA : A = φ ≫ g)
      (hc : c ≫ φ⟦(1 : ℤ)⟧' = j.hom ≫ m) (hg : n ≫ p = g) :
      ∃ (c' : S ⟶ Ux⟦(1 : ℤ)⟧) (φ' : Ux ⟶ X'), c' = c ∧ A = φ' ≫ p ∧
        c' ≫ φ'⟦(1 : ℤ)⟧' = j.hom ≫ m ≫ n⟦(1 : ℤ)⟧' ∧ φ' = φ ≫ n :=
    ⟨c,φ ≫ n,rfl,by rw [hA,← hg,Category.assoc],by
      rw [CategoryTheory.Functor.map_comp,← Category.assoc,hc,Category.assoc],rfl⟩
  obtain ⟨c,φ,hcc,hA,hC,hφ⟩ := key _ _ _ n _ _ _ _ ha hc
    (gr.trans ((bigJFixed_loop_map_eq ..).trans (relativeDmCotangentChangeBaseMap_eq_descent ..).symm))
  subst hcc
  refine ⟨u,d,t,s,ev,Θx,⟨_,_,_,_,_,_,_⟩,y,_,j,φ,⟨i,hi,rfl⟩,hs,orb,can,eqv,dom,hA,hC,
    (bigJFixed_series_split_iff ..).mpr hσ,(bigJFixed_series_torus_iff ..).mpr w1,
    (bigJFixed_series_torus_iff ..).mpr w2,(bigJFixed_series_torus_iff ..).mpr w3,hmov,fun w' => ?_⟩
  rw [hφ]
  exact (Category.assoc _ _ _).trans (congrArg (fun f => R.map r ≫ f) ((congrArg (fun q => _ ≫ q) (bigJFixed_loop_map_eq ..)).trans <| bigJFixed_descent_change P.theory.hM hQ.1 (SDM base).isAlgebraicStack x.left J F' O w dd w'))

end HodgeAtoms.Stack

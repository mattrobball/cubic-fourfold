module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.adjoint_scalar
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.trace_pair_equiv
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import Mathlib.CategoryTheory.Adjunction.Additive
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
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
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "wr(" h "," f ")" => Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h f
local notation "wl(" f "," h ")" => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f h
local notation "aa(" f "," g "," h ")" => Bicategory.associator (B := SchPseudofunctor.{0}) f g h
local notation "Tor[" S "]" => schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left

/-- **Direct image of a character scalar.** For a map `π : U ⟶ M` of Deligne–Mumford stacks
and a map `f` from `M` to the rank one split torus, the derived direct image along `π` sends
the scalar of the character `χ` pulled back along `π` followed by `f` to the scalar of `χ`
pulled back along `f`. -/
theorem bigJFixed_direct_image_scalar {S : Scheme.{0}} {U M : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (f : StackInGroupoids.Hom M Tor[S]) (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
    (A : D[U]) :
    (R*(π,hM,hU)).map (derivedUnitAction (Z := U) (dmMonomialEndo (π.vcomp f) χ) A) =
      derivedUnitAction (Z := M) (dmMonomialEndo f χ) ((R*(π,hM,hU)).obj A) := by
  have adj : dmStackDerivedPullback π hM hU ⊣ R*(π,hM,hU) :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).derivedAdj
  exact bigJFixed_adjoint_scalar adj
    (fun K => derivedUnitAction (Z := M) (dmMonomialEndo f χ) K)
    (fun B => derivedUnitAction (Z := U) (dmMonomialEndo (π.vcomp f) χ) B)
    (fun g => derivedUnitAction_naturality g)
    (fun K => bigJFixed_character_map π hM hU f χ K) A

/-- **A character summand passes through a direct image.** For `π : U ⟶ M` and maps `f`, `g`
from `M`, `U` to the rank one split torus with `π` followed by `f` equal to `g`, the derived
direct image along `π` sends a spectral summand of an operator minus the `g`-scalar of `χ`
to a spectral summand of the image operator minus the `f`-scalar of `χ`. -/
theorem bigJFixed_direct_image_spectral {S : Scheme.{0}} {U M : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (f : StackInGroupoids.Hom M Tor[S]) (g : StackInGroupoids.Hom U Tor[S])
    (hg : π.vcomp f = g) (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
    {K N : D[U]} (P : Retract N K) (a : K ⟶ K)
    (h : bigJFixed_spectral_retract (a - derivedUnitAction (Z := U) (dmMonomialEndo g χ) K) P) :
    bigJFixed_spectral_retract ((R*(π,hM,hU)).map a -
      derivedUnitAction (Z := M) (dmMonomialEndo f χ) ((R*(π,hM,hU)).obj K))
      (P.map (R*(π,hM,hU))) := by
  subst g
  have adj : dmStackDerivedPullback π hM hU ⊣ R*(π,hM,hU) :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).derivedAdj
  have hL : (dmStackDerivedPullback π hM hU).Additive := dmStackDerivedPullback_additive π hM hU
  have hR : (R*(π,hM,hU)).Additive := adj.right_adjoint_additive
  have h2 := bigJFixed_spectral_map (R*(π,hM,hU)) _ P h
  rw [CategoryTheory.Functor.map_sub, bigJFixed_direct_image_scalar π hM hU f χ K] at h2
  exact h2

/-- **A character summand passes through pull, push, pull.** For Deligne–Mumford stacks with
maps `Fm : U ⟶ X`, `π : U ⟶ M`, `x : Q ⟶ M` and maps `f`, `g`, `k` from `X`, `M`, `Q` to the
rank one split torus that agree on `U` and on `Q`, the functor pull along `Fm`, push along
`π`, pull along `x` sends a spectral summand of an operator minus the `f`-scalar of `χ` to a
spectral summand of the image operator minus the `k`-scalar of `χ`. -/
theorem bigJFixed_index_spectral_chain {S : Scheme.{0}} {X U M Q : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hQ : IsDeligneMumford Q)
    (Fm : StackInGroupoids.Hom U X) (π : StackInGroupoids.Hom U M) (x : StackInGroupoids.Hom Q M)
    (f : StackInGroupoids.Hom X Tor[S]) (g : StackInGroupoids.Hom M Tor[S])
    (k : StackInGroupoids.Hom Q Tor[S])
    (h1 : Fm.vcomp f = π.vcomp g) (h2 : x.vcomp g = k)
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
    {Z V : D[X]} (b : Z ⟶ Z) (R : Retract V Z)
    (h : bigJFixed_spectral_retract (b - derivedUnitAction (Z := X) (dmMonomialEndo f χ) Z) R) :
    let L := dmStackDerivedPullback Fm hX hU ⋙ R*(π,hM,hU) ⋙ dmStackDerivedPullback x hM hQ
    bigJFixed_spectral_retract (L.map b -
      derivedUnitAction (Z := Q) (dmMonomialEndo k χ) (L.obj Z)) (R.map L) := by
  intro L
  have a1 := bigJFixed_character_pull Fm hX hU f (π.vcomp g) h1 χ R b h
  have a2 := bigJFixed_direct_image_spectral π hM hU g (π.vcomp g) rfl χ _ _ a1
  exact bigJFixed_character_pull x hM hQ g k h2 χ _ _ a2

/-- **Centre weights of the index complex.** For a prestable theory `P` of the fixed locus
`F`, a test stack `Q` with a map `x` to the stable map stack and a point `z` of the rank one
split torus, the functor pull along the universal map, push along the universal curve, pull
along `x` sends a spectral summand of an operator on a complex on `F` minus the scalar of the
character `χ` at `z` to a spectral summand of the image operator minus the scalar of `χ` at
`z` on `Q`. -/
theorem bigJFixed_index_spectral {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
    (P : PrestableTheory F m β) {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (x : StackOver.Hom Q M(F,m,β))
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (χ : Fin 1 →₀ ℤ) {Z V : D[schemeStack F.scheme]} (b : Z ⟶ Z) (R : Retract V Z)
    (h : bigJFixed_spectral_retract (b - derivedUnitAction (Z := schemeStack F.scheme)
      (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) χ) Z) R) :
    let L : D[schemeStack F.scheme] ⥤ D[Q.X] :=
      dmStackDerivedPullback P.theory.F (SDM F.scheme) P.theory.hU ⋙
      (R*(fst(P.p,P.q),P.theory.hM,P.theory.hU) :
        D[twoFibreProductStack P.p P.q] ⥤ D[M(F,m,β).X]) ⋙
      dmStackDerivedPullback x.left P.theory.hM hQ.1
    bigJFixed_spectral_retract (L.map b - derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) χ) (L.obj Z)) (R.map L) := by
  let U := twoFibreProductStack P.p P.q
  let M₀ := M(F,m,β)
  let π : StackInGroupoids.Hom U M₀.X := fst(P.p,P.q)
  let ρ : StackInGroupoids.Hom U P.C := TauCeti.Stack.twoFiberProduct.snd P.p P.q
  obtain ⟨eq⟩ := P.theory.valid.2.1
  obtain ⟨ep⟩ := P.theory.valid.2.2.1
  let u : Cell(U,schemeStack base;P.theory.F.vcomp (schemeStackMap F.structureMap),π.vcomp M₀.toBase) :=
    P.theory.eF ≪≫ wl(ρ,eq.symm) ≪≫ aa(ρ,P.q,P.theory.b).symm ≪≫
      wr((twoFibreProductComm P.p P.q).symm,P.theory.b) ≪≫ aa(π,P.p,P.theory.b) ≪≫ wl(π,ep)
  let r := schemeStackMap z.left
  have h1 : P.theory.F.vcomp ((schemeStackMap F.structureMap).vcomp r) =
      π.vcomp (M₀.toBase.vcomp r) :=
    hom_schemeStack_eq_of_iso
      (aa(P.theory.F,schemeStackMap F.structureMap,r).symm ≪≫ wr(u,r) ≪≫ aa(π,M₀.toBase,r))
  have hw : x.left.vcomp M₀.toBase = Q.toBase := Over.w x
  have e2 : (x.left.vcomp M₀.toBase).vcomp r = x.left.vcomp (M₀.toBase.vcomp r) :=
    hom_schemeStack_eq_of_iso (aa(x.left,M₀.toBase,r))
  have h2 : x.left.vcomp (M₀.toBase.vcomp r) = Q.toBase.vcomp r :=
    e2.symm.trans (congrArg (fun c => c.vcomp r) hw)
  exact bigJFixed_index_spectral_chain (SDM F.scheme) P.theory.hU P.theory.hM hQ.1
    P.theory.F π x.left _ _ _ h1 h2 χ b R h

end HodgeAtoms.Stack

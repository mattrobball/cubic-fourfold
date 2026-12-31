module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_output.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_seed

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

attribute [local irreducible] instCategoryDerivedCategory
variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) {Y : SmoothProjectiveComplexVariety}
    (Z : D[schemeStack Y.scheme]) {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z)
    (hZ : IsBundleComplex Z) {W₀ : StackInGroupoids.{0}} (pr₀ : St W₀ ⟶ St Q.X)
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St W₀ ⟶ St (schemeStack L₀.left))
    (w₀ : St Q.X ⟶ St W₀)
    {s₀ : St Q.X ⟶ St W₀} (us : s₀ ≫ pr₀ ≅ 𝟙 (St Q.X))

include hZ in
seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- In the absence of arms, the identity on the domain is the common loop.
The marked isomorphism gives both the surviving lines and the restrictions
for every evaluation. -/
theorem bigJFixed_joint_seed :
    ∀ (k : ℕ) (m : Fin 1 → ℕ) (W : Fin 1 → SmoothProjectiveComplexVariety)
    (f : ∀ j, (W j).over ⟶ Y.over)
    (_hfix : ∀ (V : Scheme.{0}) (y : (St GP(L₀,Y)).obj ⟨op V⟩) (z : V ⟶ (W 0).scheme),
      y.snd.down.as = z ≫ (f 0).left →
        (((actY.smul.app ⟨op V⟩).toFunctor).obj y).down.as = y.snd.down.as)
    (β : ∀ i, H₂(W i))
    (u : Fin 0 ↪ Fin (m 0)) (v : ∀ w : Fin 0, Fin (m w.succ))
    (c : Fin k → Fin 1) (a : ∀ j, Fin (m (c j)))
    (x : ∀ i, StackOver.Hom Q M(W i,m i,β i)) {d : H₂(Y)} (g : StackOver.Hom Q M(Y,k,d))
    (ρ : Fin k → Fin (m 0))
    (_hρ : ∀ l, (⟨c l,a l⟩ : Σ i, Fin (m i)) = ⟨0,ρ l⟩),
    let x₁ := g
    let x₂ := x 0
    let L := CoGrothendieck.map x₁.left
    let R := CoGrothendieck.map x₂.left
    (∃ u : L ⋙ stableMapCurve Y k d ≅ R ⋙ stableMapCurve (W 0) (m 0) (β 0),
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily (W 0) (m 0) (β 0)).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ (f 0).left =
        ((stableMapFamily Y k d).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      (∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1)) →
    let y := fun i j => (x i).left.vcomp ev(W i,m i,β i,f i,j)
    ∀ (B : Fin 1 → D[Q.X]) (dB : ∀ i, B i ⟶ B i)
      (b : ∀ i j (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;y i j,s) → (B i ⟶ tg(Y,hQ,Z,s)))
      (E : ∀ i, Fin (m i) → StackFiniteLocallyFreeModule Q.X)
      (r : ∀ i, Fin (m i) → ∀ R : CommRingCat.{0}, (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
      (P : PrestableTheory Y k d)
      (μ : P.CurveModel) {V₀},
      bigJFixed_section_loops pr₀ w₀ us actY t₀ g P V₀ →
      bigJFixed_centre_orbit hQ Z pt hW act α (f 0) (x 0) (B 0) (dB 0) (b 0) →
    ∀ L : Fin (m 0) → StackFiniteLocallyFreeModule M(W 0,m 0,β 0).X,
      (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (L j) ≅ stableMapPsiPowerCotangentModule (W 0) (m 0) (β 0)
        (stableMapDMRealization_dm (W 0) (m 0) (β 0)).1
        (chosenStableMapMarkedCotangentPresentation (W 0) (m 0) (β 0)
          (stableMapDMRealization_dm (W 0) (m 0) (β 0)).1) j)) →
      (∀ j, E 0 j = stackFiniteLocallyFree_pullback (x 0).left (L j)) →
      (∀ j, r 0 j = fun _ _ => 1) →
    ∃ ω, V₀ ω ∧ (∀ j, BigJFixedSurvivor (g.left.vcomp P.p) ω μ.b j (E (c j) (a j)) (r (c j) (a j))) ∧
      bigJFixed_orbit_output hQ Z pt hW act α m u v c a y B dB b g P μ ω := by
  intro k m W f hfix β u v c a x d g ρ hρ x₁ x₂ L R h y B dB b E r P μ V₀ h₀ cent L₀ hL hE hr
  obtain ⟨P₂,μ₂,e₂,m₂,law⟩ := (bigJFixed_centre_orbit_iff ..).mp cent
  obtain ⟨iso,hb,ht,hm⟩ := h
  have id := bigJFixed_section_centre pr₀ w₀ us actY t₀ g P V₀ μ h₀ (W 0).scheme (f 0).left
    (fun z => ⟨iso.hom.app z ≫ ((stableMapFamily (W 0) (m 0) (β 0)).obj (R.obj z)).fiber.of.obj.map ≫
      pullback.fst _ _, by rw [Category.assoc,Category.assoc]; exact ht z⟩) hfix
  refine ⟨Iso.refl _,id,?_,(bigJFixed_orbit_output_iff ..).mpr ?_⟩
  · intro j
    refine Eq.subst (motive := fun q : Σ i, Fin (m i) =>
      BigJFixedSurvivor (g.left.vcomp P.p) (Iso.refl _) μ.b j (E q.1 q.2) (r q.1 q.2))
      (hρ j).symm ?_
    dsimp only
    rw [hE,hr]
    exact bigJFixed_survivor_centre (F := W 0) (β := β 0) g (x 0) μ ρ iso hb hm j (L₀ (ρ j)) (hL (ρ j)).some
  · intro T z A x₀ w orb t L' R' opZ _
    obtain ⟨j,hj,he⟩ := bigJFixed_single_orbit (F := W 0) (β := β 0) hQ (f 0) g (x 0) Z hZ pt hW act α
      A w (B 0) (b 0) P P₂ μ μ₂ ρ iso hb ht hm e₂ m₂ x₀ (dB 0) orb law
    exact bigJFixed_orbit_seed Y k m u v c a ρ hρ T y z A B w b t L' R' x₀ dB opZ j hj he

end HodgeAtoms.Stack

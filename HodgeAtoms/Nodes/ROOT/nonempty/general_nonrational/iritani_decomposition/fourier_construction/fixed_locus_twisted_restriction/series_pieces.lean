module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_centre_spectral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
set_option quotPrecheck false
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY

variable {S : Scheme.{0}} {F Y : Over S} (i : F ⟶ Y)
    {B : StackOver S} (hB : IsDeligneMumford B.X)
    {M U : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (π : St U ⟶ St M) (f : St U ⟶ rep F.left) (xc : St B.X ⟶ St M)
    {T : StackInGroupoids.{0}} (hT : IsDeligneMumford T)
    (p a : St T ⟶ rep Y.left) {G : Over S} (group : St T ⟶ rep G.left)
    (pt : Over.mk (𝟙 S) ⟶ G) (K : D[schemeStack Y.left])
    (α : pull(a,dm Y.left,hT).obj K ⟶ pull(p,dm Y.left,hT).obj K)
    {N : D[schemeStack F.left]}
    (Rt : Retract N (pull(sm i.left,dm Y.left,dm F.left).obj K))
    (l : pull(sm i.left,dm Y.left,dm F.left).obj K ⟶ pull(sm i.left,dm Y.left,dm F.left).obj K)
    {n : ℕ} (J : schemePower F n ⟶ schemePower Y n)
    (hk : ∀ j : Fin n, (sm pr(F,n,j) ≫ sm i.left : rep (schemePower F n).left ⟶ rep Y.left) =
      sm J.left ≫ sm pr(Y,n,j))
    (v : StackOver.Hom B (schemeOverStack (schemePower F n)))
    (z₀ : Over.mk (𝟙 S) ⟶ (splitTorusOver S (ULift.{0} (Fin 1))).X)
    {Uw Y₀ : D[B.X]} (x : Uw ⟶ Uw) (Pf : Retract Y₀ Uw)
    {BA Fa : Fin n → D[B.X]} (dA : ∀ j, BA j ⟶ BA j) (Ra : ∀ j, Retract (Fa j) (BA j))

/-- At the trivial character the fixed sections of the total, the centre and the arms
are spectral in the order of the marks. In the coordinates of the power, the node operators
have the twice pulled back fixed retract as their spectral summand. -/
theorem bigJFixed_series_pieces
    (hl : bigJFixed_node_action (dm F.left) (dm Y.left) hT p a group
      ((sm F.hom).vcomp (sm pt.left)) K α (sm i.left) l)
    (htR : bigJFixed_spectral_retract (l - 𝟙 _) Rt)
    (hPf₀ : bigJFixed_spectral_retract
      (x - derivedUnitAction (Z := B.X) (dmMonomialEndo (B.toBase.vcomp (sm z₀.left))
        (0 : Fin 1 →₀ ℤ)) Uw) Pf)
    (ha : ∀ j, bigJFixed_spectral_retract (dA j - 𝟙 _) (Ra j)) :
    let L : D[schemeStack F.left] ⥤ D[B.X] := pull(f,dm F.left,hU) ⋙
      (R*(π,hM,hU) : D[U] ⥤ D[M]) ⋙ pull(xc,hM,hB)
    let W := pull(sm i.left,dm Y.left,dm F.left).obj K
    let e₂ := pull(xc,hM,hB).mapIso ((R*(π,hM,hU) : D[U] ⥤ D[M]).mapIso
      ((dmDerivedPullbackCompIso (sm i.left) f (dm Y.left) (dm F.left) hU).symm.app K))
    let Rc : Retract (L.obj N) (L.obj W) := ((((Rt.map pull(f,dm F.left,hU)).trans
      ((dmDerivedPullbackCompIso (sm i.left) f (dm Y.left) (dm F.left) hU).app K).symm.retract).map
        (R*(π,hM,hU))).map pull(xc,hM,hB)).trans e₂.symm.retract
    let Aw := Fin.cons (α := fun _ : Fin (n+1) => D[B.X]) (L.obj W) BA
    let Fs := Fin.cons (α := fun _ : Fin (n+1) => D[B.X]) (L.obj N) Fa
    let Ps := Fin.cons (α := fun j => Retract (Fs j) (Aw j)) Rc Ra
    let opA := Fin.cons (α := fun j => Aw j ⟶ Aw j) (L.map l - 𝟙 (L.obj W)) fun j => dA j - 𝟙 (BA j)
    let u : St B.X ⟶ rep (schemePower F n).left := v.left
    let t := fun j : Fin n => (u ≫ sm J.left) ≫ sm pr(Y,n,j)
    let ζ := fun j : Fin n =>
      (dmDerivedPullbackCompIso (sm pr(Y,n,j)) (u ≫ sm J.left) (dm Y.left)
        (dm (schemePower Y n).left) hB).app K ≪≫
      (dmDerivedPullbackCompIso (sm J.left) u (dm (schemePower Y n).left)
        (dm (schemePower F n).left) hB).app
          (pull(sm pr(Y,n,j),dm Y.left,dm (schemePower Y n).left).obj K) ≪≫
      (pull(u,dm (schemePower F n).left,hB).mapIso
        (((dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,j)) (dm Y.left) (dm F.left)
          (dm (schemePower F n).left)).app K).symm ≪≫
        eqToIso (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left =>
          pull(c,dm Y.left,dm (schemePower F n).left).obj K) (hk j)) ≪≫
        (dmDerivedPullbackCompIso (sm pr(Y,n,j)) (sm J.left) (dm Y.left)
          (dm (schemePower Y n).left) (dm (schemePower F n).left)).app K)).symm
    bigJFixed_spectral_retract (x - 𝟙 Uw) Pf ∧
    (∀ j, bigJFixed_spectral_retract (opA j) (Ps j)) ∧
    ∃ e : ∀ j, pull(t j,dm Y.left,hB).obj K ⟶ pull(t j,dm Y.left,hB).obj K,
      (∀ j, bigJFixed_node_action hB (dm Y.left) hT p a group
        (B.toBase.vcomp (sm pt.left)) K α (t j) (e j)) ∧
      ∀ j, bigJFixed_spectral_retract ((ζ j).inv ≫ (e j - 𝟙 _) ≫ (ζ j).hom)
        ((Rt.map pull(sm pr(F,n,j),dm F.left,dm (schemePower F n).left)).map
          pull(u,dm (schemePower F n).left,hB)) := by
  intro L W e₂ Rc Aw Fs Ps opA u t ζ
  refine ⟨?_, ?_, ?_⟩
  · rw [bigJFixed_character_zero] at hPf₀
    exact hPf₀
  · refine Fin.cases ?_ (fun j => ha j)
    exact bigJFixed_class_centre_spectral (dm Y.left) (dm F.left) hU hM hB
      (sm i.left) π f xc K Rt l htR
  · let r := fun j : Fin n => u ≫ sm pr(F,n,j)
    let c := fun j : Fin n =>
      Bicategory.associator (B := SchPseudofunctor.{0}) u (sm J.left) (sm pr(Y,n,j)) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u (eqToIso (hk j).symm) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) u (sm pr(F,n,j)) (sm i.left)).symm
    let E := fun j => ((dmDerivedPullbackCompIso (sm i.left) (r j) (dm Y.left) (dm F.left) hB).symm ≪≫
      dmEtaleDerivedTwoMorphism (dm Y.left) hB (c j).symm).app K
    refine ⟨fun j => (E j).inv ≫ pull(r j,dm F.left,hB).map l ≫ (E j).hom, ?_, ?_⟩
    · intro j
      have h1 : (sm pr(F,n,j)).vcomp (sm F.hom) = sm (schemePower F n).hom := by
        rw [← schemeStackMap_comp_eq]
        exact congrArg schemeStackMap (WidePullback.π_arrow (fun _ : Fin n => F.hom) j)
      have h2 : u.vcomp (sm (schemePower F n).hom) = B.toBase := Over.w v
      have hb := Bicategory.associator (B := SchPseudofunctor.{0}) u (sm pr(F,n,j)) (sm F.hom) ≪≫
        eqToIso ((congrArg (fun z => u.vcomp z) h1).trans h2)
      exact bigJFixed_node_pull (dm F.left) (dm Y.left) hT p a group _ K α (sm i.left) l hl
        hB (r j) _ ((Bicategory.associator (B := SchPseudofunctor.{0}) (r j) (sm F.hom)
          (sm pt.left)).symm ≪≫ Bicategory.whiskerRightIso hb (sm pt.left)) _ (c j).symm
    · intro j
      let H := pull(sm pr(F,n,j),dm F.left,dm (schemePower F n).left)
      let G' := pull(u,dm (schemePower F n).left,hB)
      let Dp := dmDerivedPullbackCompIso (sm pr(F,n,j)) u (dm F.left) (dm (schemePower F n).left) hB
      have hcoord : (E j).inv ≫ Dp.hom.app W = (ζ j).hom := by
        have he := dmEtaleDerivedTwoMorphism_symm_hom_app (dm Y.left) hB (c j).symm K
        exact (Category.assoc _ _ _).trans ((congrArg (fun z => z ≫ _ ≫ _) he.symm).trans
          (bigJFixed_power_coordinate hB (dm (schemePower F n).left) (dm (schemePower Y n).left)
            (dm F.left) (dm Y.left) u (sm pr(F,n,j)) (sm i.left) (sm J.left) (sm pr(Y,n,j)) (hk j) K))
      have alg {X Y Z : D[B.X]} (a : X ⟶ X) (b : Z ⟶ Z) (e : X ≅ Y) (z : Y ≅ Z) (d : X ⟶ Z)
          (hc : e.inv ≫ d = z.hom) (hn : a ≫ d = d ≫ b) :
          z.inv ≫ (e.inv ≫ a ≫ e.hom - 𝟙 Y) ≫ z.hom = b - 𝟙 Z := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Iso.inv_hom_id,
          Category.assoc, Category.assoc, ← hc, Iso.hom_inv_id_assoc, hn, ← Category.assoc e.inv,
          hc, Iso.inv_hom_id_assoc]
      have : H.Additive := dmStackDerivedPullback_additive _ _ _
      have : G'.Additive := dmStackDerivedPullback_additive _ _ _
      have eq := alg _ _ (E j) (ζ j) _ hcoord (Dp.hom.naturality l)
      have hs := bigJFixed_spectral_map G' _ _ (bigJFixed_spectral_map H _ _ htR)
      have sub : G'.map (H.map (l - 𝟙 W)) = G'.map (H.map l) - 𝟙 _ :=
        (congrArg G'.map ((H.map_sub (f := l) (g := 𝟙 W)).trans
          (congrArg (fun a => H.map l - a) (H.map_id W)))).trans
          ((G'.map_sub (f := H.map l) (g := 𝟙 (H.obj W))).trans (congrArg (fun a => G'.map (H.map l) - a) (G'.map_id _)))
      exact (congrArg (fun b => bigJFixed_spectral_retract b ((Rt.map H).map G'))
        (sub.trans eq.symm)).mp hs

end HodgeAtoms.Stack

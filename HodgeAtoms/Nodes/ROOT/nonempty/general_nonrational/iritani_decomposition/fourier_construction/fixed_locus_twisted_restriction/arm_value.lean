module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.map_value_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "evC(" F "," s "," hY "," hU "," hM "," e ")" =>
  (dmDerivedPullbackCompIso F s hY hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM e

/-- Comparing the two lifts of a marked section to a common family transports
the coefficient action to evaluation on derived sections. -/
theorem bigJFixed_arm_intertwine {M U N U' Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hU : IsDeligneMumford U) (hN : IsDeligneMumford N) (hU' : IsDeligneMumford U')
    (hY : IsDeligneMumford Y) (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    {π' : StackInGroupoids.Hom U' N}
    (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    (s' : StackInGroupoids.Hom N U')
    (c' : Cell(N, N; Pseudofunctor.StrongTrans.id N.toSchPseudofunctor, s'.vcomp π'))
    {t : StackInGroupoids.Hom M Y} (η : Cell(M, Y; s.vcomp F, t)) {t' : StackInGroupoids.Hom N Y}
    {g₁ : StackInGroupoids.Hom N M} (k₁ : StackInGroupoids.Hom U' U)
    (a₁ : Cell(U', M; π'.vcomp g₁, k₁.vcomp π)) {F'₁ : StackInGroupoids.Hom U' Y}
    (ε₁ : Cell(U', Y; k₁.vcomp F, F'₁))
    (κ₁ : Cell(N, U; s'.vcomp k₁, g₁.vcomp s))
    (hπ₁ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g₁ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a₁ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s' k₁ π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₁ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g₁ ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g₁).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g₁ c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g₁ s π).symm)
    (η'₁ : Cell(N, Y; s'.vcomp F'₁, t')) (ζ₁ : Cell(N, Y; g₁.vcomp t, t'))
    (hη₁ : (Bicategory.associator (B := SchPseudofunctor.{0}) s' k₁ F).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₁ F ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) g₁ s F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g₁ η ≪≫ ζ₁ =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε₁ ≪≫ η'₁)
    {g₂ : StackInGroupoids.Hom N M} (k₂ : StackInGroupoids.Hom U' U)
    (a₂ : Cell(U', M; π'.vcomp g₂, k₂.vcomp π)) {F'₂ : StackInGroupoids.Hom U' Y}
    (ε₂ : Cell(U', Y; k₂.vcomp F, F'₂))
    (κ₂ : Cell(N, U; s'.vcomp k₂, g₂.vcomp s))
    (hπ₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g₂ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g₂ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a₂ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s' k₂ π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₂ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g₂ ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g₂).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g₂ c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g₂ s π).symm)
    (η'₂ : Cell(N, Y; s'.vcomp F'₂, t')) (ζ₂ : Cell(N, Y; g₂.vcomp t, t'))
    (hη₂ : (Bicategory.associator (B := SchPseudofunctor.{0}) s' k₂ F).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₂ F ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) g₂ s F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g₂ η ≪≫ ζ₂ =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε₂ ≪≫ η'₂)

    (Z : D[Y])
    (χ : (dmStackDerivedPullback F'₁ hY hU').obj Z ⟶ (dmStackDerivedPullback F'₂ hY hU').obj Z) :
    let V := (R*(π,hM,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)
    let W := (dmStackDerivedPullback t hY hM).obj Z
    let L := dmStackDerivedPullback g₁ hM hN
    let H := dmStackDerivedPullback g₂ hM hN
    let p := (evC(t,g₁,hY,hM,hN,ζ₁)).hom.app Z
    let q := (evC(t,g₂,hY,hM,hN,ζ₂)).hom.app Z
    ∀ (d : L.obj V ⟶ H.obj V) (e : L.obj W ⟶ H.obj W),
      d ≫ mapBaseChange hM hU hU' hY π F k₂ hN a₂ ε₂ Z =
        mapBaseChange hM hU hU' hY π F k₁ hN a₁ ε₁ Z ≫ (R*(π',hN,hU')).map χ →
      e ≫ q = p ≫ (evC(F'₁,s',hY,hU',hN,η'₁)).inv.app Z ≫
        (dmStackDerivedPullback s' hU' hN).map χ ≫ (evC(F'₂,s',hY,hU',hN,η'₂)).hom.app Z →
      L.map (mapValue hM hU hY π F s c η Z) ≫ e = d ≫ H.map (mapValue hM hU hY π F s c η Z) := by
  intro V W L H p q d e hd he
  have h₁ := mapValue_baseChange hM hU hN hU' hY π F k₁ a₁ ε₁ s c s' c' κ₁ hπ₁ η η'₁ ζ₁ hη₁ Z
  have h₂ := mapValue_baseChange hM hU hN hU' hY π F k₂ a₂ ε₂ s c s' c' κ₂ hπ₂ η η'₂ ζ₂ hη₂ Z
  apply (cancel_mono q).mp
  rw [Category.assoc, he, Category.assoc d, h₂, ← Category.assoc d, hd, Category.assoc,
    bigJFixed_mapValueNatural, ← Category.assoc, h₁, Category.assoc]

end HodgeAtoms.Stack

namespace HodgeAtoms
open HodgeAtoms.Stack

/-- A separating action on the normal directions identifies the invariant
part of an evaluation and annihilates the complementary part after projection. -/
theorem bigJFixed_arm_separate {C : Type*} [Category* C] [Preadditive C]
    {V W D L Z : C} (B : Retract D V) (z : V ⟶ W) (E A : W ⟶ W)
    (change : W ⟶ Z) (out : W ⟶ L) (inj : L ⟶ Z)
    (hz : z ≫ E = B.r ≫ B.i ≫ z) (ha : E ≫ A = E) (ho : E ≫ out = out)
    (hn : ∃ c : W ⟶ Z, change - out ≫ inj = (A - 𝟙 W) ≫ c) :
    let w := B.i ≫ z ≫ out
    let b := 𝟙 V - B.r ≫ B.i
    B.i ≫ z ≫ change = w ≫ inj ∧ b ≫ z ≫ out = 0 ∧
      b ≫ B.r = 0 ∧ Epi (b + B.r ≫ B.i) := by
  intro w b
  obtain ⟨c,hc⟩ := hn
  have h : E ≫ change = E ≫ out ≫ inj := by
    apply sub_eq_zero.mp
    rw [← Preadditive.comp_sub, hc, ← Category.assoc, Preadditive.comp_sub, ha,
      Category.comp_id, sub_self, CategoryTheory.Limits.zero_comp]
  have hi : B.i ≫ z ≫ E = B.i ≫ z := by rw [hz, B.retract_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have eq := congrArg (fun f => B.i ≫ z ≫ f) h
    simpa only [w, Category.assoc, reassoc_of% hi] using eq
  · have hb : B.r ≫ B.i ≫ z ≫ out = z ≫ out := by
      rw [← Category.assoc B.i, ← Category.assoc B.r, ← hz, Category.assoc, ho]
    unfold b
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb, sub_self]
  · unfold b
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, B.retract, Category.comp_id, sub_self]
  · unfold b
    rw [sub_add_cancel]
    infer_instance

end HodgeAtoms

namespace HodgeAtoms
open HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "OnBase" Q:max => StackOver.ofSlice (Q).val (Q).property.1 (Q).property.2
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

local notation "evC(" F "," s "," hY "," hU "," hM "," e ")" =>
  (dmDerivedPullbackCompIso F s hY hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM e


/-- On the last arm of an ordered normalization, evaluation at the gluing
mark satisfies the two fixed triangle equations. The comparison of actions
is given on the common pointed family over the torus product. -/
theorem bigJFixed_arm_value {S : Scheme.{0}} (r : ℕ)
    (Q : FppfSliceStack S) (hM : IsDeligneMumford (OnBase Q).X)
    {U U' Y X : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hU' : IsDeligneMumford U') (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (π : StackInGroupoids.Hom U (OnBase Q).X) (F : StackInGroupoids.Hom U Y)
    (s : StackInGroupoids.Hom (OnBase Q).X U)
    (c : Cell((OnBase Q).X, (OnBase Q).X; Pseudofunctor.StrongTrans.id (OnBase Q).X.toSchPseudofunctor, s.vcomp π))
    (u : StackInGroupoids.Hom (OnBase Q).X X) (j : StackInGroupoids.Hom X Y)
    (η : Cell((OnBase Q).X, Y; s.vcomp F, u.vcomp j))
    {K : D[Y]} {J : D[X]}
    (l : J ⟶ (dmStackDerivedPullback j hY hX).obj K)
    (m : (dmStackDerivedPullback j hY hX).obj K ⟶ J) :
    let G := splitTorusOver S (ULift.{0} (Fin r))
    let act := trivialDmStackGroupAction G Q
    let N : StackInGroupoids.{0} := (groupSchemeActionProduct G.X (OnBase Q)).X
    let hN := groupSchemeActionProduct_isDeligneMumford G (OnBase Q) hM
    let hNN := groupSchemeActionTriple_isDeligneMumford G (OnBase Q) hM
    let g₁ : StackInGroupoids.Hom N (OnBase Q).X := groupSchemeActionProjectionPseudofunctor G.X (OnBase Q)
    let g₂ : StackInGroupoids.Hom N (OnBase Q).X := act.smul
    let t : StackInGroupoids.Hom (OnBase Q).X Y := u.vcomp j
    let Z : D[Y] := complexDual K
    let V := (R*(π,hM,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)
    let W := (dmStackDerivedPullback t hY hM).obj Z
    ∀ (d : EquivariantActionGroupoidDescent S G.X hM act V hN (smallEtaleHasDerivedCategory _)
         hNN (smallEtaleHasDerivedCategory _))
      (e : EquivariantActionGroupoidDescent S G.X hM act W hN (smallEtaleHasDerivedCategory _)
         hNN (smallEtaleHasDerivedCategory _))
      (T : SplitTorusWeightSummandsObjData r Q hM V d)
      {π' : StackInGroupoids.Hom U' N}
    (s' : StackInGroupoids.Hom N U')
    (c' : Cell(N, N; Pseudofunctor.StrongTrans.id N.toSchPseudofunctor, s'.vcomp π'))
    {t' : StackInGroupoids.Hom N Y}
    (k₁ : StackInGroupoids.Hom U' U)
    (a₁ : Cell(U', (OnBase Q).X; π'.vcomp g₁, k₁.vcomp π)) {F'₁ : StackInGroupoids.Hom U' Y}
    (ε₁ : Cell(U', Y; k₁.vcomp F, F'₁))
    (κ₁ : Cell(N, U; s'.vcomp k₁, g₁.vcomp s))
    (hπ₁ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g₁ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a₁ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s' k₁ π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₁ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g₁ ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g₁).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g₁ c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g₁ s π).symm)
    (η'₁ : Cell(N, Y; s'.vcomp F'₁, t')) (ζ₁ : Cell(N, Y; g₁.vcomp t, t'))
    (hη₁ : (Bicategory.associator (B := SchPseudofunctor.{0}) s' k₁ F).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₁ F ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) g₁ s F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g₁ η ≪≫ ζ₁ =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε₁ ≪≫ η'₁)
    (k₂ : StackInGroupoids.Hom U' U)
    (a₂ : Cell(U', (OnBase Q).X; π'.vcomp g₂, k₂.vcomp π)) {F'₂ : StackInGroupoids.Hom U' Y}
    (ε₂ : Cell(U', Y; k₂.vcomp F, F'₂))
    (κ₂ : Cell(N, U; s'.vcomp k₂, g₂.vcomp s))
    (hπ₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g₂ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g₂ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a₂ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s' k₂ π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₂ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g₂ ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g₂).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g₂ c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g₂ s π).symm)
    (η'₂ : Cell(N, Y; s'.vcomp F'₂, t')) (ζ₂ : Cell(N, Y; g₂.vcomp t, t'))
    (hη₂ : (Bicategory.associator (B := SchPseudofunctor.{0}) s' k₂ F).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₂ F ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) g₂ s F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g₂ η ≪≫ ζ₂ =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' ε₂ ≪≫ η'₂)


    (χ : (dmStackDerivedPullback F'₁ hY hU').obj Z ⟶ (dmStackDerivedPullback F'₂ hY hU').obj Z),
    d.descentIso.hom ≫ mapBaseChange hM hU hU' hY π F k₂ hN a₂ ε₂ Z =
        mapBaseChange hM hU hU' hY π F k₁ hN a₁ ε₁ Z ≫ (R*(π',hN,hU')).map χ →
    e.descentIso.hom ≫ (evC(t,g₂,hY,hM,hN,ζ₂)).hom.app Z =
        (evC(t,g₁,hY,hM,hN,ζ₁)).hom.app Z ≫ (evC(F'₁,s',hY,hU',hN,η'₁)).inv.app Z ≫
        (dmStackDerivedPullback s' hU' hN).map χ ≫ (evC(F'₂,s',hY,hU',hN,η'₂)).hom.app Z →
    let E := derivedWeightProjector r Q hM W e 1
    let H := dmStackDerivedPullback u hX hM
    let a := dmDerivedPullbackCompIso j u hY hX hM
    let change := a.hom.app Z ≫ H.map (dualPullback hY hX j K)
    let out := a.hom.app Z ≫ H.map (dualPullback hY hX j K ≫ complexDualMap l)
    let inj := H.map (complexDualMap m)
    ∀ (A : W ⟶ W), E ≫ A = E → E ≫ out = out →
    (∃ C, change - out ≫ inj = (A - 𝟙 W) ≫ C) →
    let z := mapValue hM hU hY π F s c η Z
    let B := T.split 1
    let w := B.i ≫ z ≫ out
    let b := 𝟙 V - B.r ≫ B.i
    B.i ≫ z ≫ change = w ≫ inj ∧ b ≫ z ≫ out = 0 ∧
      b ≫ B.r = 0 ∧ Epi (b + B.r ≫ B.i) := by
  intro G act N hN hNN g₁ g₂ t Z V W d e T π' s' c' t'
    k₁ a₁ F'₁ ε₁ κ₁ hπ₁ η'₁ ζ₁ hη₁ k₂ a₂ F'₂ ε₂ κ₂ hπ₂ η'₂ ζ₂ hη₂ χ hd he
    E H a change out inj A ha ho hn z B
  have hz : IsEquivariantDerivedHom hM act d e z := by
    apply (isEquivariantDerivedHom_iff hM act d e z).mpr
    exact bigJFixed_arm_intertwine hM hU hN hU' hY π F s c s' c' η
      k₁ a₁ ε₁ κ₁ hπ₁ η'₁ ζ₁ hη₁ k₂ a₂ ε₂ κ₂ hπ₂ η'₂ ζ₂ hη₂ Z χ
      d.descentIso.hom e.descentIso.hom hd he
  have comm : z ≫ E = B.r ≫ B.i ≫ z := by
    rw [← Category.assoc B.r, show B.r ≫ B.i = _ from T.split_r_i 1]
    exact (splitTorus_derivedWeightDecomposition r Q hM).2.2.1 d e z hz 1
  exact bigJFixed_arm_separate B z E A change out inj comm ha ho hn

end HodgeAtoms

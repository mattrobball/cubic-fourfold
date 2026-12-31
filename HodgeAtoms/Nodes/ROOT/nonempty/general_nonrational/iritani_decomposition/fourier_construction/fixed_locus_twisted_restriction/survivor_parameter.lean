module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_unique
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2


local notation "YS(" Y ")" => (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),
  schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver S₀)


local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- The group coordinate on a product gives the parameter for the reindexed
action, with the prescribed values at the unit and the chosen section. -/
theorem bigJFixed_survivor_parameter {S : Scheme.{0}} (G T : Grp (Over S))
    (σ : G.X ⟶ T.X) [IsMonHom σ] (Q : StackOver S) :
    let W := groupSchemeActionProduct G.X Q
    let a := actFst (G := G.X) Q.toBase
    ∀ (w : St Q.X ⟶ St W.X)
      (_ : w ≫ₛ a = Q.toBase ≫ₛ schemeStackMap (MonObj.one (X := G.X)).left)
      (_ : w ≫ₛ groupSchemeActionProjectionPseudofunctor G.X Q = Pseudofunctor.StrongTrans.id (St Q.X)),
    ∃ t : StackOver.Hom W ⟨schemeStack T.X.left, schemeStackMap T.X.hom⟩,
      t.left = a ≫ₛ schemeStackMap σ.left ∧
      ∀ (V : Scheme.{0}) (x : (St Q.X).obj ⟨op V⟩),
      ((ap(t.left,V)).obj ((ap(w,V)).obj x)).down.as =
        (1 : Over.mk (((ap(W.toBase,V)).obj ((ap(w,V)).obj x)).down.as) ⟶ T.X).left := by
  intro W a w hw hw'
  have va : ∀ {A B C D : StackInGroupoids.{0}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D), (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
    fun a b c => Category.assoc (obj := StackInGroupoids.{0}) a b c
  have h₀ : a ≫ₛ schemeStackMap G.X.hom = W.toBase :=
    hom_schemeStack_eq_of_iso (X := W.X) (S := S)
      (TauCeti.Stack.twoFiberProduct.iso.{1,0} (schemeStackMap G.X.hom) Q.toBase)
  have ht : (a ≫ₛ schemeStackMap σ.left) ≫ₛ schemeStackMap T.X.hom = W.toBase := by
    rw [va,← schemeStackMap_comp_eq,Over.w,h₀]
  refine ⟨Over.homMk (a ≫ₛ schemeStackMap σ.left) ht,rfl,?_⟩
  have h₁ : (MonObj.one (X := G.X)).left ≫ σ.left = (MonObj.one (X := T.X)).left :=
    congrArg (fun k => Over.Hom.left k) (IsMonHom.one_hom (f := σ))
  have he : w ≫ₛ (a ≫ₛ schemeStackMap σ.left) =
      Q.toBase ≫ₛ schemeStackMap (MonObj.one (X := T.X)).left := by
    rw [← va,hw,va,← schemeStackMap_comp_eq,h₁]
  have hb : w ≫ₛ W.toBase = Q.toBase := by
    change w ≫ₛ (groupSchemeActionProjectionPseudofunctor G.X Q ≫ₛ Q.toBase) = Q.toBase
    refine (va (A := Q.X) (B := W.X) (C := Q.X) (D := schemeStack S) w
      (groupSchemeActionProjectionPseudofunctor G.X Q) Q.toBase).symm.trans ?_
    rw [hw']
    exact Category.id_comp (obj := StackInGroupoids.{0}) Q.toBase
  intro V x
  have h := congrArg (fun k : St Q.X ⟶ St (schemeStack T.X.left) => ((ap(k,V)).obj x).down.as) he
  refine h.trans ?_
  have hb' := congrArg (fun k : St Q.X ⟶ St (schemeStack S) => ((ap(k,V)).obj x).down.as) hb
  rw [schemeStackMap_def]
  change ((ap(Q.toBase,V)).obj x).down.as ≫ (MonObj.one (X := T.X)).left =
    ((ap(w ≫ₛ W.toBase,V)).obj x).down.as ≫ (MonObj.one (X := T.X)).left
  exact congrArg (· ≫ (MonObj.one (X := T.X)).left) hb'.symm

/-- Restriction through the identity has the same underlying map. -/
theorem bigJFixed_survivor_action {S : Scheme.{0}} (T : Grp (Over S))
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val)
    (a : A.action ⟶ B.action)
    (b : A.action ⟶ (B.restrictGroup (yonedaGrp.map (𝟙 T))).action) (h : a ≍ b) :
    coherentActionUnderlyingMap T X A Y B a =
      coherentActionUnderlyingMap T X A Y (B.restrictGroup (yonedaGrp.map (𝟙 T))) b := by
  have aux (C : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val) (e : C = B)
      (c : A.action ⟶ C.action) (hc : a ≍ c) :
      coherentActionUnderlyingMap T X A Y B a = coherentActionUnderlyingMap T X A Y C c := by
    subst C
    cases hc
    rfl
  exact aux _ (B.restrictGroup_yonedaGrp_id T) b h

local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "I₁" => ULift.{0} (Fin 1)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ I₁
local notation "G₀" => splitTorusOver Ground I₁
local notation "ρ" => splitTorusOverSpecIso ℂ I₁
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ I₁) κ

/-- All labels at the common section give the surviving scalar for the
prescribed loop after the change of group. -/
theorem bigJFixed_survivor_family (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver Torus) [ModObj (Torus).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y Torus hT n β).action
    ∀ {X : FppfSliceStack S₀} (α : (trivialCoherentAction (yonedaGrp.obj Torus) X.val).action ⟶ B)
      {hG : IsGroupoidValued (markedCurveStack.{0} n)}
      {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
      (N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
      (i₀ : Fin n) (_ : IsPrestableMarkedCotangentRepresentation i₀ hG hS N)
      (χ : I₁ →₀ ℤ)
      (_ : BigJFixedLabelWeight Torus X ⟨markedCurveStack n,hG,hS⟩ (α ≫ (stableMapLabelledCurveForgetting Y Torus hT n β).choose) N
        (fun U g => (charUnit (ρ).symm χ (𝟙 U ≫ g)).val))

      {P : PrestableTheory Y n β} (m : P.CurveModel) {Q : StackOver S₀}
      (p : StackOver.Hom Q (OnBase X)),
    let W := groupSchemeActionProduct (G₀).X Q
    let j : St W.X ⟶ St Q.X := groupSchemeActionProjectionPseudofunctor (G₀).X Q
    let fst : St W.X ⟶ St (schemeStack (G₀).X.left) := actFst (G := (G₀).X) Q.toBase
    ∀ (w : St Q.X ⟶ St W.X)
    (_ : w ≫ₛ fst = Q.toBase ≫ₛ schemeStackMap (MonObj.one (X := (G₀).X)).left)
    (_ : w ≫ₛ j = Pseudofunctor.StrongTrans.id (St Q.X))
    {L : Over S₀} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (δ : (Torus).X ⟶ L) (_ : (schemeTargetAction Torus Y.over).choose.smul =
      (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    (σ : Torus ⟶ Torus) (t₀ : St W.X ⟶ St (schemeStack L.left))
    (_ : fst ≫ₛ schemeStackMap (((ρ).hom.hom.hom ≫ σ.hom.hom).left ≫ δ.left) = t₀)
    (s : St Q.X ⟶ St W.X) (us : s ≫ j ≅ 𝟙 (St Q.X)),
    let M : FppfSliceStack S₀ := ⟨(degreeStableMapProperty Y n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
    let i := coherentActionUnderlyingMap Torus X (trivialCoherentAction (yonedaGrp.obj Torus) X.val)
      M (degreeStableMapCoherentAction Y Torus hT n β) α
    ∀ (g : StackOver.Hom Q (stableMapDMRealization Y n β))
      (_ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X)
        (G := St (stableMapDMRealization Y n β).X)) (p.left.vcomp i.left) g.left),
    ∀ (E : StackFiniteLocallyFreeModule (OnBase X).X),
    Nonempty (E.carrier ≅ (stackFiniteLocallyFree_pullback i.left
      (stackFiniteLocallyFree_pullback (Z := (stableMapDMRealization Y n β).X)
        (Y := ⟨markedCurveStack n,hG,hS⟩) (P.p ≫ m.b) N)).carrier) →
    ∀ V : (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X) (G := St P.B))
      (g.left.vcomp P.p) (g.left.vcomp P.p)) → Prop,
    bigJFixed_section_loops (Y := Y) (k := n) (β := β) (Q := Q) (W := W.X) j w (s := s) us aY t₀ g P V →
    ∀ (f₀ : St Q.X ⟶ St (schemeStack (G₀).X.left)) (κ : Fin 1 →₀ ℤ)
      (_ : σ ≫ ch χ = ch up[κ]) (_ : s ≫ₛ fst = f₀),
    ∀ u, V u → BigJFixedSurvivor (g.left.vcomp P.p) u m.b i₀
      (stackFiniteLocallyFree_pullback p.left E)
      (fun R x => (Scheme.Γ.map ((ap(f₀,Spec R)).obj x).down.as.op) (splitTorusMonomial Ground κ)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α hG hS N i₀ hN χ hv P m Q p W j fst w hw hw' L _ aY δ ha σ t₀ hg s us
  dsimp only
  intro g he E hE V hV f₀ κ hc hf v hVv
  let b := (ρ).hom.hom.hom ≫ σ.hom.hom
  obtain ⟨t,ht,hu⟩ := bigJFixed_survivor_parameter G₀ Torus b Q w hw hw'
  let l : StackOver.Hom W Q := Over.homMk j rfl
  have va : ∀ {A B C D : StackInGroupoids.{0}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D), (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
    fun a b c => Category.assoc (obj := StackInGroupoids.{0}) a b c
  have hδ : t.left ≫ₛ schemeStackMap δ.left = t₀ := by
    rw [ht]
    exact (va (A := W.X) fst (schemeStackMap b.left) (schemeStackMap δ.left)).trans
      ((congrArg (fun k => fst ≫ₛ k) (schemeStackMap_comp_eq b.left δ.left).symm).trans hg)
  have hs : s ≫ₛ t.left = f₀ ≫ₛ schemeStackMap b.left := by
    rw [ht]
    exact (va (A := Q.X) (B := W.X) s fst (schemeStackMap b.left)).symm.trans
      (congrArg (fun k => k ≫ₛ schemeStackMap b.left) hf)
  obtain ⟨u,hVu,h⟩ := bigJFixed_survivor_point Y hT n β α N i₀ hN χ hv m l p t w hu aY δ ha
    t₀ hδ s us g he E hE V hV f₀ σ κ hc hs
  obtain rfl := bigJFixed_section_unique m j w hw hw' us hV u v hVu hVv
  exact h

end HodgeAtoms.Stack

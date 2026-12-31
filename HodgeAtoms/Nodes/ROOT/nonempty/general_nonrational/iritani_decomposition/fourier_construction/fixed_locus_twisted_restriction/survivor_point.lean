module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_label
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_rebase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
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

/-- The scalar of a labelled marking at a section is preserved by
the isomorphism between the fixing and the chosen stable map. -/
theorem bigJFixed_survivor_selected (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S₀))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    ∀ {X : FppfSliceStack S₀} (α : (trivialCoherentAction (yonedaGrp.obj T) X.val).action ⟶ B)
      {hG : IsGroupoidValued (markedCurveStack.{0} n)}
      {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
      (N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
      (v : ∀ U : Over S₀, (U ⟶ T.X) → Γ(U.left,⊤))
      (_ : BigJFixedLabelWeight T X ⟨markedCurveStack n,hG,hS⟩ (α ≫ (stableMapLabelledCurveForgetting Y T hT n β).choose) N v)

      {P : PrestableTheory Y n β} (m : P.CurveModel) {W Q : StackOver S₀}
      (j : StackOver.Hom W Q) (p : StackOver.Hom Q (OnBase X))
    (t : StackOver.Hom W ⟨schemeStack T.X.left, schemeStackMap T.X.hom⟩)
    (w : St Q.X ⟶ St W.X)
    (_hw : ∀ (V : Scheme.{0}) (x : (St Q.X).obj ⟨op V⟩),
      ((ap(t.left,V)).obj ((ap(w,V)).obj x)).down.as =
        (1 : Over.mk (((ap(W.toBase,V)).obj ((ap(w,V)).obj x)).down.as) ⟶ T.X).left)
    {L : Over S₀} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (δ : T.X ⟶ L) (_ha : (schemeTargetAction T Y.over).choose.smul =
      (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    (t₀ : St W.X ⟶ St (schemeStack L.left))
    (_hg : t.left.vcomp (schemeStackMap δ.left) = t₀)
    (s : St Q.X ⟶ St W.X) (us : s ≫ j.left ≅ 𝟙 (St Q.X)),
    let M : FppfSliceStack S₀ := ⟨(degreeStableMapProperty Y n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
    let i := coherentActionUnderlyingMap T X (trivialCoherentAction (yonedaGrp.obj T) X.val)
      M (degreeStableMapCoherentAction Y T hT n β) α
    ∀ (g : StackOver.Hom Q (stableMapDMRealization Y n β))
      (_ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X)
        (G := St (stableMapDMRealization Y n β).X)) (p.left.vcomp i.left) g.left),
    ∀ V : (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X) (G := St P.B))
      (g.left.vcomp P.p) (g.left.vcomp P.p)) → Prop,
    bigJFixed_section_loops j.left w us aY t₀ g P V →
    ∃ u, V u ∧ ∀ S (x : ob(Q.X,S)), ∃ (U : Over S₀) (e : U.left = S) (b : U ⟶ T.X),
      eqToHom e.symm ≫ b.left = ((ap(t.left,S)).obj ((ap(s,S)).obj x)).down.as ∧
      BigJFixedLoopScalar (g.left.vcomp P.p) u m.b N S x ((eqToHom e.symm).appTop.hom (v U b)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α hG hS N v hv P m W Q j p t w hw L _ aY δ ha t₀ hg s us M i g he V hV
  let x : StackOver.Hom Q (stableMapDMRealization Y n β) :=
    (show Q.toOver ⟶ (OnBase X).toOver from p) ≫
      (show (OnBase X).toOver ⟶ (stableMapDMRealization Y n β).toOver from (coherentActionUnderlyingMap T X (trivialCoherentAction (yonedaGrp.obj T) X.val)
        ⟨(degreeStableMapProperty Y n β).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
        (degreeStableMapCoherentAction Y T hT n β) α))
  obtain ⟨R,hR,hc⟩ := bigJFixed_section_rebase j.left w us aY t₀ g P V hV x he
  obtain ⟨u,hu,h⟩ := bigJFixed_loop_selected Y T hT n β α N v hv m j p t w hw
    aY δ ha t₀ hg s us x (Eq.refl (@CategoryStruct.comp SchPseudofunctor.{0} _
      (St Q.toOver.left) (St (OnBase X).toOver.left) (St (stableMapDMRealization Y n β).X)
      p.left (coherentActionUnderlyingMap T X (trivialCoherentAction (yonedaGrp.obj T) X.val)
        ⟨(degreeStableMapProperty Y n β).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
        (degreeStableMapCoherentAction Y T hT n β) α).left)) R hR
  obtain ⟨r,hr,he'⟩ := hc u hu
  refine ⟨r,hr,fun S z => ?_⟩
  obtain ⟨U,e,b,hb,hz⟩ := h S z
  exact ⟨U,e,b,hb,bigJFixed_loop_scalar_conjugate (Bicategory.whiskerRightIso he P.p)
    u r he' m.b N S z _ hz⟩

/-- Compare the ordinary line after the change to the ordering cover. -/
theorem bigJFixed_survivor_carrier {Q F M B D : StackInGroupoids.{0}}
    (p : St Q ⟶ St F) (i : St F ⟶ St M) (g : St Q ⟶ St M) (he : p ≫ i ≅ g)
    (a : St M ⟶ St B) (b : St B ⟶ St D)
    (E : StackFiniteLocallyFreeModule F) (N : StackFiniteLocallyFreeModule D)
    (h : Nonempty (E.carrier ≅ (stackFiniteLocallyFree_pullback (Z := F) i
      (stackFiniteLocallyFree_pullback (Z := M) (Y := D) (a ≫ b) N)).carrier)) :
    Nonempty ((stackFiniteLocallyFree_pullback (Z := Q) p E).carrier ≅
      (stackFiniteLocallyFree_pullback (Z := Q) (Y := D) ((g ≫ a) ≫ b) N).carrier) := by
  exact ⟨stackFiniteLocallyFree_pullbackCarrierIso (W := Q) (Z := F) p h.some ≪≫
    stackFiniteLocallyFree_pullbackCompIso (W := Q) (Z := F) (Y := M) p i
      (stackFiniteLocallyFree_pullback (Y := D) (Z := M) (a ≫ b) N) ≪≫
    stackFiniteLocallyFree_pullbackCompIso (W := Q) (Z := M) (Y := D) (p ≫ i) (a ≫ b) N ≪≫
    (pullback_carrier_iso_of_modification (X := Q)
      (Bicategory.whiskerRightIso (Bicategory.whiskerRightIso he.symm a) b ≪≫
       α_ (p ≫ i) a b) N).some⟩

local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "I₁" => ULift.{0} (Fin 1)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ I₁
local notation "G₀" => splitTorusOver Ground I₁
local notation "ρ" => splitTorusOverSpecIso ℂ I₁
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ I₁) κ

/-- At a section the ordinary marked line and its transported character
together form the surviving marking used in gluing. -/
theorem bigJFixed_survivor_point (Y : SmoothProjectiveComplexVariety)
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

      {P : PrestableTheory Y n β} (m : P.CurveModel) {W Q : StackOver S₀}
      (j : StackOver.Hom W Q) (p : StackOver.Hom Q (OnBase X))
    (t : StackOver.Hom W ⟨schemeStack (Torus).X.left, schemeStackMap (Torus).X.hom⟩)
    (w : St Q.X ⟶ St W.X)
    (_hw : ∀ (V : Scheme.{0}) (x : (St Q.X).obj ⟨op V⟩),
      ((ap(t.left,V)).obj ((ap(w,V)).obj x)).down.as =
        (1 : Over.mk (((ap(W.toBase,V)).obj ((ap(w,V)).obj x)).down.as) ⟶ (Torus).X).left)
    {L : Over S₀} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (δ : (Torus).X ⟶ L) (_ha : (schemeTargetAction Torus Y.over).choose.smul =
      (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    (t₀ : St W.X ⟶ St (schemeStack L.left))
    (_hg : t.left.vcomp (schemeStackMap δ.left) = t₀)
    (s : St Q.X ⟶ St W.X) (us : s ≫ j.left ≅ 𝟙 (St Q.X)),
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
    bigJFixed_section_loops j.left w us aY t₀ g P V →
    ∀ (f₀ : St Q.X ⟶ St (schemeStack (G₀).X.left))
      (σ : Torus ⟶ Torus) (κ : Fin 1 →₀ ℤ)
      (_ : σ ≫ ch χ = ch up[κ])
      (_ : s.vcomp t.left = f₀.vcomp (schemeStackMap ((ρ).hom.hom.hom ≫ σ.hom.hom).left)),
    ∃ u, V u ∧ BigJFixedSurvivor (g.left.vcomp P.p) u m.b i₀
      (stackFiniteLocallyFree_pullback p.left E)
      (fun R x => (Scheme.Γ.map ((ap(f₀,Spec R)).obj x).down.as.op) (splitTorusMonomial Ground κ)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α hG hS N i₀ hN χ hv P m W Q j p t w hw L _ aY δ ha t₀ hg s us
  dsimp only
  intro g he E hE V hV
    f₀ σ κ hc hf
  obtain ⟨u,hu,hs⟩ := bigJFixed_survivor_selected Y Torus hT n β α N _ hv m j p t w hw
    aY δ ha t₀ hg s us g he V hV
  refine ⟨u,hu,(BigJFixedSurvivor_iff ..).mpr ⟨hG,hS,N,hN,?_,?_⟩⟩
  · exact bigJFixed_survivor_carrier (Q := Q.X) (F := (OnBase X).X)
      (M := (stableMapDMRealization Y n β).X) (B := P.B) (D := ⟨markedCurveStack n,hG,hS⟩)
      p.left _ g.left he P.p m.b E N hE
  · exact fun R x => bigJFixed_loop_character (W := W.X) u m.b N s t.left f₀ σ χ κ hc hf hs (Spec R) x

end HodgeAtoms.Stack

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.extension_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.square_sections
public import Mathlib.AlgebraicGeometry.QuasiAffine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.model_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe w
set_option backward.isDefEq.respectTransparency false
/-- A classifying square with a vertical invariant isomorphism on a fully faithful model of the target satisfying the unit and cocycle diagrams defines an equivariant classifying map. -/
theorem frameClassOfDiagram {S : Scheme.{0}} {T : Over S} [GrpObj T] {M : StackOver S}
    (a : DmStackGroupAction (G := T) M.X M.toBase) (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (g : StackOver.Hom M (quotientStackOver G.X (Over.mk (𝟙 S))))
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (cart : IsTwoCartesian (A := schemeStack p.U) (B := schemeStack S)
      (C := M.X) (D := (quotientStackOver G.X (Over.mk (𝟙 S))).X)
      (p.map.vcomp M.toBase) p.map (quotientAtlasMap G.X (Over.mk (𝟙 S))) g.left)
    {B : Type*} [Category* B] (J : (sliceExtension (quotientSlice G.X (Over.mk (𝟙 S)))).CoGrothendieck ⥤ B)
    [J.Full] [J.Faithful] (π : B ⥤ Scheme.{0}) (hj : J ⋙ π = Pseudofunctor.CoGrothendieck.forget (sliceExtension (quotientSlice G.X (Over.mk (𝟙 S)))))
    (C : M.X.toSchPseudofunctor.CoGrothendieck ⥤ B)
    (e : map g.left ⋙ J ≅ C) (he : ∀ x, ∃ h, π.map (e.hom.app x) = eqToHom h)
    (data :
    let q := groupSchemeActionProjectionPseudofunctor T M
    let m := a.mulWhisker
    let r := a.faceDrop
    let b := a.assoc.vcomp a.actWhisker
    let u₀ := a.unitMap_snd.trans a.one_smul.symm
    let u₁ := a.mulWhisker_snd.trans a.faceDrop_snd.symm
    let u₂ := (equivariantLinearization_hbq S T a).symm
    let u₃ := a.mul_smul.symm
    ∃ i : map q ⋙ C ≅ map a.smul ⋙ C,
      (∀ z, ∃ h, π.map (i.hom.app z) = eqToHom h) ∧
      (∀ x : M.X.toSchPseudofunctor.CoGrothendieck, i.hom.app ((map a.unitMap).obj x) =
        eqToHom (congrArg (fun k => C.obj ((map k).obj x)) u₀)) ∧
      ∀ x : (tripDom (G := T) M.toBase).toSchPseudofunctor.CoGrothendieck,
        i.hom.app ((map m).obj x) =
        eqToHom (congrArg (fun k => C.obj ((map k).obj x)) u₁) ≫
        i.hom.app ((map r).obj x) ≫
        eqToHom (congrArg (fun k => C.obj ((map k).obj x)) u₂) ≫
        i.hom.app ((map b).obj x) ≫
        eqToHom (congrArg (fun k => C.obj ((map k).obj x)) u₃)) :
    Nonempty (EquivariantFrameClassifyingMap (M := M) a p) := by
  let q := groupSchemeActionProjectionPseudofunctor T M
  have post {Z : SchPseudofunctor.{0}}
      {m n : Z ⟶ (groupSchemeActionProduct T M).X.toSchPseudofunctor}
      {f k : (groupSchemeActionProduct T M).X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor}
      (h : m.vcomp f = n.vcomp k) : m.vcomp (f.vcomp g.left) = n.vcomp (k.vcomp g.left) := by
    rw [← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc, h]
  have u₀ := a.unitMap_snd.trans a.one_smul.symm
  have u₁ := a.mulWhisker_snd.trans a.faceDrop_snd.symm
  have u₂ := (equivariantLinearization_hbq S T a).symm
  have u₃ := a.mul_smul.symm
  obtain ⟨i,hi,hu,hm⟩ := data
  obtain ⟨lin,one,mul⟩ := frameModelDescent (G := sliceExtension (quotientSlice G.X (Over.mk (𝟙 S)))) q a.smul g.left a.unitMap a.mulWhisker
    a.faceDrop (a.assoc.vcomp a.actWhisker) u₀ u₁ u₂ u₃
    J π hj C e he i hi hu hm (post u₀) (post u₁) (post u₂) (post u₃)
  exact ⟨{ D := G, g := g, cart := cart, lin := lin, unit := one, mult := mul }⟩

variable {S : Scheme.{0}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (hG : ∀ X : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨X⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)
    (a : DmStackGroupAction (G := T.X) (StackOver.ofSlice F hG hs).X (StackOver.ofSlice F hG hs).toBase)
    (ha : a.smul = sliceExtensionActionMorphism hG hs act)
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Smooth G.X.hom]

include ha

/-- A classifying square marked by a linearized torsor functor on the slice gives an equivariant classifying map on the stack over schemes. -/
theorem frameClassOfModel
    (L : F.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (W : FrameTorsorLinearization act G L)
    (g : StackOver.Hom (StackOver.ofSlice F hG hs) (quotientStackOver G.X (Over.mk (𝟙 S))))
    (e : map g.left ⋙ sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))) ≅
      sliceExtensionTotalComparison F ⋙ L)
    (he : ∀ x, ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map (e.hom.app x) = eqToHom h)
    (p : SmoothAtlas (StackOver.ofSlice F hG hs).X.toSchPseudofunctor)
    (cart : IsTwoCartesian (A := schemeStack p.U) (B := schemeStack S)
      (C := (StackOver.ofSlice F hG hs).X) (D := (quotientStackOver G.X (Over.mk (𝟙 S))).X)
      (p.map.vcomp (StackOver.ofSlice F hG hs).toBase) p.map
      (quotientAtlasMap G.X (Over.mk (𝟙 S))) g.left) :
    Nonempty (EquivariantFrameClassifyingMap (M := StackOver.ofSlice F hG hs) a p) := by
  let B := quotientSlice G.X (Over.mk (𝟙 S))
  have hj := sliceExtensionTotalComparison_isEquivalence B
  exact @frameClassOfDiagram S T.X _ (StackOver.ofSlice F hG hs) a G _ _ g p cart B.CoGrothendieck _
    (sliceExtensionTotalComparison B) hj.full hj.faithful (totalProj B) (totalComparison_forget B)
    (sliceExtensionTotalComparison F ⋙ L) e he (frameActionOnExtension hG hs act a ha W)

/-- A rigid universal frame over a quasi-affine scheme, with representing torsors on all objects and a compatible linearization, supplies a smooth affine atlas and its equivariant classifying square. -/
theorem frameAtlasFromCoordinates
    {A : FrameTransportSystem.{0,w} F} {D : FrameBasisAction A G.X}
    {R : FrameTotalTransport A D} (W : FrameTotalLinearization R act)
    (u : F.CoGrothendieck) (φ : A.Fr u.base u.fiber) (hu : u.base.left.IsQuasiAffine)
    (univ : ∀ V Y (v : A.Fr V Y), ∃! p : V ⟶ u.base,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj u.fiber ⟶ Y, A.push f (A.pull p φ) = v)
    (rigid : ∀ V Y (p : V ⟶ u.base) (f g : (F.map p.op.toLoc).toFunctor.obj u.fiber ⟶ Y),
      A.push f (A.pull p φ) = A.push g (A.pull p φ) → f = g)
    (Q : ∀ x : F.CoGrothendieck, QuotientStackObj G.X (Over.mk (𝟙 S)) x.base)
    (τ : ∀ x, A.Fr (Q x).E ((F.map (Q x).π.op.toLoc).toFunctor.obj x.fiber))
    (X : ∀ x, FrameTotalCoordinates R x (Q x).π (τ x)) :
    let M := StackOver.ofSlice F hG hs
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      IsRepresentableWith affineOverTest p.map ∧
      Nonempty (EquivariantFrameClassifyingMap (M := M) a p) := by
  intro M
  obtain ⟨L,⟨I⟩,h,hm,s,sp,su,sn⟩ := frameTotalLinearizedClassifier W Q τ X
  have unique := frameTotalUniversal R hG u φ univ rigid
  let t := fun (x : F.CoGrothendieck) (v : x ⟶ u) => s x (R.res v φ)
  have ht (x : F.CoGrothendieck) l (hl : l ≫ (L.obj x).fiber.π = eqToHom (h x).symm) :
      ∃! v, t x v = l := by
    obtain ⟨w,hw,hw'⟩ := su x l hl
    obtain ⟨v,hv,hv'⟩ := unique x w
    exact ⟨v,(congrArg (s x) hv).trans hw,fun y hy => hv' y (hw' _ hy)⟩
  have hn {x y : F.CoGrothendieck} (f : x ⟶ y) (v : y ⟶ u) :
      t x (f ≫ v) ≫ ((torsorTotalSpace G).map (L.map f)).hom = f.base ≫ t y v := by
    dsimp only [t]
    rw [R.comp, sn]
  obtain ⟨g,e,he,p,hp⟩ := frameSquareOfSections F G hG hs L h hm u t
    (fun x v => sp x (R.res v φ)) ht hn
  obtain ⟨sm,sur,aff⟩ := frameAtlasOfCartesian G p g hp
  let P : SmoothAtlas M.X.toSchPseudofunctor := ⟨u.base.left,p,sm,sur⟩
  exact ⟨P,hu,aff,frameClassOfModel hG hs act a ha G L I g e he P hp⟩

end HodgeAtoms

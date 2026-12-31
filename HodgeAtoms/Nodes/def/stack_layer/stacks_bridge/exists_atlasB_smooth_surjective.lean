module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactPointRepresentative
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.Surjective
public import StacksFrontier.CategoryTheory.TwoYoneda.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_smooth_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.fiber_iso_to_cat_fibered_in_groupoids_iff
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import StacksFrontier.AlgebraicGeometry.Stacks.ObjectMorphismFactor
import StacksFrontier.AlgebraicGeometry.Stacks.PointsSurjective
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
import StacksFrontier.CategoryTheory.TwoYoneda.RepresentedPoint

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The atlas of `𝒳` restricted to `B` is a smooth surjective 1-morphism `f₀` from the scheme
stack of the atlas site object to
`⟨toCatFiberedInGroupoids B S hS 𝒳, isAlgebraicStack_toCatFiberedInGroupoids B S hS 𝒳 h𝒳 hA⟩`;
along two site morphisms `s₁ s₂ : T ⟶ A.U`, the composites with `f₀` are 2-isomorphic if and only
if the objects `A.map(s₁)` and `A.map(s₂)` of `𝒳` over `T` are isomorphic (`f₀` is the 2-Yoneda
morphism of the atlas object); and the two-Yoneda evaluation of `f₀` at the atlas site object is
isomorphic to the fibre object of the identity of `A.U` through the atlas. -/
@[blueprint "def.stack_layer.stacks_bridge.exists_atlasB_smooth_surjective"]
theorem exists_atlasB_smooth_surjective
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U) :
    let Xb : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS :=
      ⟨toCatFiberedInGroupoids B S hS 𝒳,
        isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩
    ∃ f₀ : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
        (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⟶ Xb,
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS f₀ ∧
        Stacks.AlgebraicGeometry.Stack.IsSurjective B S hS f₀ ∧
        (∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
            (s₁ s₂ : T ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)),
          Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS s₁ ≫ f₀ ≅
              Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS s₂ ≫ f₀) ↔
            Nonempty ((A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
                (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
                  ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s₁⟩⟩) ≅
              (A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
                (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
                  ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s₂⟩⟩))) ∧
        Nonempty ((Stacks.CategoryTheory.Functor.twoYonedaEvaluation
            (toCatFiberedInGroupoids B S hS 𝒳).val.p
            (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).obj f₀.hom.hom ≅
          ⟨toCatFiberedInGroupoidsObj B S hS
              (⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A),
                (A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
                ToBigFppfObj B S hS 𝒳),
            toCatFiberedInGroupoids_p_obj B S hS _⟩) := by
  let 𝒳B := toCatFiberedInGroupoids B S hS 𝒳
  let U : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
  let x : 𝒳B.val.p.Fiber U :=
    ⟨toCatFiberedInGroupoidsObj B S hS (⟨⟨U, (A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
        ToBigFppfObj B S hS 𝒳),
      toCatFiberedInGroupoids_p_obj B S hS _⟩
  let f₀b := Stacks.CategoryTheory.Functor.TwoYoneda.liftBased 𝒳B.val.p 𝒳B.isFiberedInGroupoids U x
  have hf₀ := Stacks.CategoryTheory.Functor.TwoYoneda.liftBasedEvaluationIso 𝒳B.val.p 𝒳B.isFiberedInGroupoids U x
  have hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS f₀b :=
    isRepresentableByAlgebraicSpaces_atlasPoint B S hS 𝒳 hA A hAU f₀b ⟨hf₀⟩
  obtain ⟨hsurj, hsm⟩ :=
    hasRelativeProperty_atlasPoint B S hS 𝒳 h𝒳 hA A hAU f₀b ⟨hf₀⟩ hrep
  refine ⟨Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom f₀b), ?_, ?_, ?_, ?_⟩
  · exact Stacks.AlgebraicGeometry.Stack.hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{u, w, u}
      B S hS (fun _ _ h => Stacks.AlgebraicGeometry.Space.IsSmooth B S hS h)
      (isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA) _ hrep hsm
  · exact Stacks.AlgebraicGeometry.Stack.pointsMap_surjective_iff_isRelativelySurjective
      B S hS _ hrep |>.2 hsurj
  · intro T s₁ s₂
    have hstr_iso : ∀ {T' : Scheme.{u}} {a b : 𝒳.X.toSchPseudofunctor.obj (.mk (Opposite.op T'))}
        (e : a ⟶ b), 𝒳.str a = 𝒳.str b := by
      intro T' a b e
      show pt (yoneda.obj S) ((𝒳.toBase.app (.mk (Opposite.op T'))).toFunctor.obj a) =
        pt (yoneda.obj S) ((𝒳.toBase.app (.mk (Opposite.op T'))).toFunctor.obj b)
      exact hom_eq (yoneda.obj S) (((𝒳.toBase.app (.mk (Opposite.op T'))).toFunctor.map e))
    have hcompA : (A.map ≫ 𝒳.toBase :
          (schemeStack A.U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) =
        Pseudofunctor.ofPresheafMap (yoneda.map (𝒳.atlasStr A)) := by
      apply strongTrans_eq_of_pt
      intro T' y
      show 𝒳.str ((A.map.app (.mk (Opposite.op T'))).toFunctor.obj y) =
        (ULift.down y).as ≫ 𝒳.atlasStr A
      have e := (Cat.Hom.toNatIso
        (A.map.naturality ((ULift.down y).as).op.toLoc)).hom.app
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
      have h1 : 𝒳.str ((A.map.app (.mk (Opposite.op T'))).toFunctor.obj y) =
          𝒳.str ((𝒳.X.toSchPseudofunctor.map ((ULift.down y).as).op.toLoc).toFunctor.obj
            ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) :=
        hstr_iso e
      rw [h1, str_pullback]
    have hstrA : ∀ {T' : Scheme.{u}}
        (y : (schemeStack A.U).toSchPseudofunctor.obj (.mk (Opposite.op T'))),
        𝒳.str ((A.map.app (.mk (Opposite.op T'))).toFunctor.obj y) =
          (ULift.down y).as ≫ 𝒳.atlasStr A := by
      intro T' y
      show pt (yoneda.obj S) (((A.map ≫ 𝒳.toBase :
          (schemeStack A.U).toSchPseudofunctor ⟶
            (schemeStack S).toSchPseudofunctor).app (.mk (Opposite.op T'))).toFunctor.obj _) = _
      rw [hcompA]
      rfl
    let p := 𝒳B.val.p
    have hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p) := 𝒳B.isFiberedInGroupoids
    have hobj : ∀ {T' : Scheme.{u}} (f : T' ⟶ A.U),
        (A.map.app (.mk (Opposite.op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f⟩⟩) =
          (A.map.app (.mk (Opposite.op T'))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) := by
      intro T' f
      congr 1
    let Aobj : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U),
        𝒳.X.toSchPseudofunctor.obj (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T'))) :=
      fun {T'} s => (A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T')))).toFunctor.obj
        (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T' ⟶ A.U)) from
          ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s⟩⟩)
    have hzstr : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U), 𝒳.str (Aobj s) = T'.hom.hom := by
      intro T' s
      have h1 := hstrA (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T' ⟶ A.U))
        from ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s⟩⟩)
      have h2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s ≫ 𝒳.atlasStr A = T'.hom.hom :=
        congrArg (fun f => f.hom) (Over.w s)
      exact h1.trans h2
    let zobj : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U), p.Fiber T' := fun {T'} s =>
      Functor.Fiber.mk (a := toCatFiberedInGroupoidsObj B S hS
        (⟨⟨T', Aobj s⟩, hzstr s⟩ : ToBigFppfObj B S hS 𝒳)) (toCatFiberedInGroupoids_p_obj B S hS _)
    let Gt := toCatFiberedInGroupoidsToObj B S hS 𝒳
    have hobjz : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U),
        Gt.obj (zobj s).val = (⟨⟨T', Aobj s⟩, hzstr s⟩ : ToBigFppfObj B S hS 𝒳) := by
      intro T' s
      rw [show (zobj s).val = toCatFiberedInGroupoidsObj B S hS
          (⟨⟨T', Aobj s⟩, hzstr s⟩ : ToBigFppfObj B S hS 𝒳) from rfl,
        toCatFiberedInGroupoidsToObj_obj]
    have hobjx : Gt.obj x.val =
        (⟨⟨U, (A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
          ToBigFppfObj B S hS 𝒳) := by
      rw [show x.val = toCatFiberedInGroupoidsObj B S hS
          (⟨⟨U, (A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
            ToBigFppfObj B S hS 𝒳) from rfl,
        toCatFiberedInGroupoidsToObj_obj]
    let θT : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U),
        ToBigFppfHom (⟨⟨T', Aobj s⟩, hzstr s⟩ : ToBigFppfObj B S hS 𝒳)
          (⟨⟨U, (A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
            ToBigFppfObj B S hS 𝒳) :=
      fun {T'} s => ⟨s, (eqToIso (hobj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s))).hom ≫
        (Cat.Hom.toNatIso (A.map.naturality ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s).op.toLoc)).hom.app
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩
    have hθbase : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U), (θT s).base = s :=
      fun {T'} s => rfl
    let θhom : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U), (zobj s).val ⟶ x.val :=
      fun {T'} s => (Functor.FullyFaithful.ofFullyFaithful Gt).preimage
        ((eqToIso (hobjz s)).hom ≫ θT s ≫ (eqToIso hobjx).inv)
    let φhom : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U),
        (Stacks.CategoryTheory.Functor.TwoYoneda.sliceObjFiber p s f₀b).val ⟶ x.val :=
      fun {T'} s => (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift p hp U x (Over.mk s)).φ
    have hbase_eqToHom : ∀ {a b : ToBigFppfObj B S hS 𝒳} (h : a = b),
        (eqToHom h).base = eqToHom (congrArg (·.base) h) := by
      intro a b h
      cases h
      rfl
    have hcartφ : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U), p.IsCartesian s (φhom s) := by
      intro T' s
      have hsc : p.IsStronglyCartesian s
          (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift p hp U x (Over.mk s)).φ :=
        (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift p hp U x (Over.mk s)).isStronglyCartesian
      exact @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _ _ _ _ _ _ _ _
        hsc
    have heqIsoHom : ∀ {X Y : ToBigFppfObj B S hS 𝒳} (h : X = Y),
        (eqToIso h).hom = eqToHom h := fun h => rfl
    have heqIsoInv : ∀ {X Y : ToBigFppfObj B S hS 𝒳} (h : X = Y),
        (eqToIso h).inv = eqToHom h.symm := fun h => rfl
    have hcartθ : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U), p.IsCartesian s (θhom s) := by
      intro T' s
      have hlift : p.IsHomLift s (θhom s) := by
        have key0 : (toBigFppfProj B S hS 𝒳).IsHomLift s
            ((eqToIso (hobjz s)).hom ≫ θT s ≫ (eqToIso hobjx).inv) := by
          refine CategoryTheory.IsHomLift.of_fac' (toBigFppfProj B S hS 𝒳) s
            ((eqToIso (hobjz s)).hom ≫ θT s ≫ (eqToIso hobjx).inv) ?_ ?_ ?_
          · exact (toBigFppfProj_obj B S hS 𝒳 _).trans
              (congrArg (·.base) (hobjz s))
          · exact (toBigFppfProj_obj B S hS 𝒳 _).trans
              (congrArg (·.base) hobjx)
          · rw [Functor.map_comp, Functor.map_comp]
            simp only [heqIsoHom, heqIsoInv, hbase_eqToHom, toBigFppfProj_map, hθbase,
              Category.assoc, eqToHom_trans]
            rw [← Category.assoc]
            simp only [eqToHom_trans]
        have key : (Gt ⋙ toBigFppfProj B S hS 𝒳).IsHomLift s (θhom s) := by
          apply CategoryTheory.IsHomLift.of_fac'
            (toCatFiberedInGroupoidsToObj B S hS 𝒳 ⋙ toBigFppfProj B S hS 𝒳) s (θhom s)
            (by rw [toCatFiberedInGroupoidsToObj_comp_proj]; exact (zobj s).property)
            (by rw [toCatFiberedInGroupoidsToObj_comp_proj]; exact x.property)
          rw [Functor.comp_map,
            (Functor.FullyFaithful.ofFullyFaithful Gt).map_preimage]
          have := key0
          have hfac := CategoryTheory.IsHomLift.fac' (toBigFppfProj B S hS 𝒳) s
            ((eqToIso (hobjz s)).hom ≫ θT s ≫ (eqToIso hobjx).inv)
          rw [hfac]
        exact Eq.mp (congrArg (fun F => F.IsHomLift s (θhom s))
          (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)) key
      have : p.IsHomLift s (θhom s) := hlift
      have : p.IsStronglyCartesian s (θhom s) := hp.isStronglyCartesian_homLift s (θhom s)
      exact inferInstanceAs (p.IsCartesian s (θhom s))
    let ziso : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U),
        zobj s ≅ Stacks.CategoryTheory.Functor.TwoYoneda.sliceObjFiber p s f₀b :=
      fun {T'} s => Stacks.CategoryTheory.Functor.fiberIsoOfCartesian s (θhom s) (φhom s) (hcartθ s) (hcartφ s)
    let Gfun : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U),
        BasedCategory.ofFunctor (Over.forget T') ⥤ᵇ BasedCategory.ofFunctor p :=
      fun {T'} s => BasedFunctor.comp (Stacks.AlgebraicGeometry.Stack.overMapBased B S hS s) f₀b
    have heveq : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U),
        (Stacks.CategoryTheory.Functor.twoYonedaEvaluation p T').obj (Gfun s) =
          Stacks.CategoryTheory.Functor.TwoYoneda.sliceObjFiber p s f₀b := by
      intro T' s
      apply Subtype.ext
      show (Gfun s).toFunctor.obj (Over.mk (𝟙 T')) = f₀b.toFunctor.obj (Over.mk s)
      have h1 : (Stacks.AlgebraicGeometry.Stack.overMapBased B S hS s).toFunctor.obj (Over.mk (𝟙 T')) =
          Over.mk s := by
        show (Over.map s).obj (Over.mk (𝟙 T')) = Over.mk s
        rw [show (Over.map s).obj (Over.mk (𝟙 T')) = Over.mk (𝟙 T' ≫ s) from rfl,
          Category.id_comp]
      show f₀b.toFunctor.obj ((Stacks.AlgebraicGeometry.Stack.overMapBased B S hS s).toFunctor.obj
        (Over.mk (𝟙 T'))) = f₀b.toFunctor.obj (Over.mk s)
      rw [h1]
    let hev : ∀ {T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : T' ⟶ U),
        (Stacks.CategoryTheory.Functor.twoYonedaEvaluation p T').obj (Gfun s) ≅ zobj s :=
      fun {T'} s => eqToIso (heveq s) ≪≫ (ziso s).symm
    have : (Stacks.CategoryTheory.Functor.twoYonedaEvaluation p T).Full :=
      Stacks.CategoryTheory.Functor.twoYonedaEvaluation_full p hp T
    have : (Stacks.CategoryTheory.Functor.twoYonedaEvaluation p T).Faithful :=
      Stacks.CategoryTheory.Functor.twoYonedaEvaluation_faithful p hp T
    have heviff : Nonempty ((Stacks.CategoryTheory.Functor.twoYonedaEvaluation p T).obj (Gfun s₁) ≅
        (Stacks.CategoryTheory.Functor.twoYonedaEvaluation p T).obj (Gfun s₂)) ↔ Nonempty (Gfun s₁ ≅ Gfun s₂) := by
      constructor
      · rintro ⟨e⟩
        exact ⟨(Functor.FullyFaithful.ofFullyFaithful
          (Stacks.CategoryTheory.Functor.twoYonedaEvaluation p T)).preimageIso e⟩
      · rintro ⟨e⟩
        exact ⟨(Stacks.CategoryTheory.Functor.twoYonedaEvaluation p T).mapIso e⟩
    constructor
    · intro h
      obtain ⟨e⟩ := h
      obtain ⟨eh, ei, ehi, eih⟩ := e
      have eG : Gfun s₁ ≅ Gfun s₂ := ⟨(eh.hom.hom : Gfun s₁ ⟶ Gfun s₂),
        (ei.hom.hom : Gfun s₂ ⟶ Gfun s₁),
        congrArg (fun η => η.hom.hom) ehi,
        congrArg (fun η => η.hom.hom) eih⟩
      obtain ⟨eev⟩ := heviff.mpr ⟨eG⟩
      exact (fiberIso_toCatFiberedInGroupoidsObj_iff B S hS (Aobj s₁) (Aobj s₂)
        (hzstr s₁) (hzstr s₂)).mp ⟨(hev s₁).symm ≪≫ eev ≪≫ hev s₂⟩
    · intro h
      obtain ⟨ez⟩ := (fiberIso_toCatFiberedInGroupoidsObj_iff B S hS (Aobj s₁) (Aobj s₂)
        (hzstr s₁) (hzstr s₂)).mpr h
      obtain ⟨eG⟩ := heviff.mp ⟨hev s₁ ≪≫ ez ≪≫ (hev s₂).symm⟩
      exact ⟨Bicategory.InducedBicategory.isoMk
        (Bicategory.InducedBicategory.isoMk eG)⟩
  · exact ⟨hf₀⟩

end HodgeAtoms.Stack.StacksBridge

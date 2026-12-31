module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.etale_local_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_aux
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Test pointwise fppf coverage of a family of essential images on
locally finite type objects of a finite type stack. -/
theorem finiteTypeAtlasCoverage {S : Scheme.{0}} (X : StackOver S)
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {ι : Type} {F : ι → SchPseudofunctor.{0}} {G : SchPseudofunctor.{0}}
    (θ : X.X.toSchPseudofunctor ⟶ G) (a : ∀ i, F i ⟶ G)
    (h : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      LocallyOfFiniteType (X.str x) → ∀ t : T,
      ∃ (V : Scheme.{0}) (f : V ⟶ T) (v : V) (i : ι), f v = t ∧ Flat f ∧
        LocallyOfFinitePresentation f ∧ (a i).localImageSieve ((θ.app ⟨op T⟩).toFunctor.obj x) f)
    (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩) (t : T) :
    ∃ (V : Scheme.{0}) (f : V ⟶ T) (v : V) (i : ι), f v = t ∧ Flat f ∧
      LocallyOfFinitePresentation f ∧ (a i).localImageSieve ((θ.app ⟨op T⟩).toFunctor.obj x) f := by
  obtain ⟨_,A,_,hA⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hX
  let Y := X.X.toSchPseudofunctor
  let E := StackInGroupoids.yonedaEquiv T X.X
  let y := (StackInGroupoids.yonedaEquiv A.U X.X).functor.obj A.map
  obtain ⟨W,p,q,hp,hw,_,_,he⟩ := A.etaleLocalAtlasLiftEta X.X (E.inverse.obj x)
  obtain ⟨w,hw⟩ := hw t
  obtain ⟨e⟩ := he t
  have k : (Y.map (q t).op.toLoc).toFunctor.obj y ≅ (Y.map (p t).op.toLoc).toFunctor.obj x :=
    (eval_vcomp_schemeStackMap (q t) A.map).some.symm ≪≫
      (StackInGroupoids.yonedaEquiv (W t) X.X).functor.mapIso e ≪≫
      (eval_vcomp_schemeStackMap (p t) (E.inverse.obj x)).some ≪≫
      (Y.map (p t).op.toLoc).toFunctor.mapIso (E.counitIso.app x)
  obtain ⟨V,f,v,i,hv,hfl,hfp,ha⟩ := h A.U y hA (q t w)
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback v w hv
  let r := pullback.snd f (q t)
  have := hp t
  refine ⟨_,r ≫ p t,z,i,?_,inferInstance,inferInstance,?_⟩
  · rw [Scheme.Hom.comp_apply,show r z = w from hz,hw]
  have hb := ((a i).localImageSieve _).downward_closed ha (pullback.fst f (q t))
  rw [pullback.condition] at hb
  let d := (Cat.Hom.toNatIso (θ.naturality (q t).op.toLoc)).symm.app y ≪≫
    (θ.app ⟨op (W t)⟩).toFunctor.mapIso k ≪≫
    (Cat.Hom.toNatIso (θ.naturality (p t).op.toLoc)).app x
  let c := (Cat.Hom.toNatIso (G.mapComp (q t).op.toLoc r.op.toLoc)).app
      ((θ.app ⟨op A.U⟩).toFunctor.obj y) ≪≫
    (G.map r.op.toLoc).toFunctor.mapIso d ≪≫
    (Cat.Hom.toNatIso (G.mapComp (p t).op.toLoc r.op.toLoc)).symm.app
      ((θ.app ⟨op T⟩).toFunctor.obj x)
  obtain ⟨b,⟨l⟩⟩ := ((a i).mem_localImageSieve_iff _ _).mp hb
  exact ((a i).mem_localImageSieve_iff _ _).mpr ⟨b,⟨l ≪≫ c⟩⟩

/-- Factor a morphism of a finite type stack through a fully faithful
substack by lifting on fppf neighbourhoods of finite type families. -/
theorem finiteTypeAtlasFactor {S : Scheme.{0}} (X : StackOver S)
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {F G : SchPseudofunctor.{0}} [F.IsStack Scheme.fppfTopology] [G.IsPrestack Scheme.fppfTopology]
    (θ : X.X.toSchPseudofunctor ⟶ G) (a : F ⟶ G)
    (ff : ∀ T : Scheme.{0}, (a.app ⟨op T⟩).toFunctor.Full ∧ (a.app ⟨op T⟩).toFunctor.Faithful)
    (h : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      LocallyOfFiniteType (X.str x) → ∀ t : T,
      ∃ (V : Scheme.{0}) (f : V ⟶ T) (v : V), f v = t ∧ Flat f ∧
        LocallyOfFinitePresentation f ∧ (a.app ⟨op V⟩).toFunctor.essImage
          ((θ.app ⟨op V⟩).toFunctor.obj ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x))) :
    ∃ b : X.X.toSchPseudofunctor ⟶ F, Nonempty (b ≫ a ≅ θ) := by
  have hf : ∀ U, (a.app U).toFunctor.FullyFaithful := fun U => by
    have := (ff U.as.unop).1
    have := (ff U.as.unop).2
    exact Functor.FullyFaithful.ofFullyFaithful _
  apply exists_strongTrans_lift_of_fullyFaithful θ a hf
  rintro ⟨⟨T⟩⟩ x
  let z := (θ.app ⟨op T⟩).toFunctor.obj x
  let R := a.localImageSieve z
  have cov := finiteTypeAtlasCoverage X hX θ (fun _ : Unit => a) (by
    intro U y hy u
    obtain ⟨V,f,v,e,fl,fp,b,⟨l⟩⟩ := h U y hy u
    exact ⟨V,f,v,(),e,fl,fp,(a.mem_localImageSieve_iff _ _).mpr
      ⟨b,⟨l ≪≫ (Cat.Hom.toNatIso (θ.naturality f.op.toLoc)).app y⟩⟩⟩) T x
  choose V f v i eq fl fp mem using cov
  have hR : R ∈ Scheme.fppfTopology T := by
    have hc : Presieve.ofArrows V f ∈ Scheme.fppfPrecoverage T :=
      (Scheme.ofArrows_mem_precoverage_iff (@Flat ⊓ @LocallyOfFinitePresentation)).mpr
        ⟨fun t => ⟨t,v t,eq t⟩,fun t => ⟨fl t,fp t⟩⟩
    refine Scheme.fppfTopology.superset_covering ((Sieve.generate_le_iff _ _).mpr ?_)
      (Precoverage.generate_mem_toGrothendieck hc)
    rintro _ _ ⟨t⟩
    exact mem t
  have := (F.isStackFor' R hR).essSurj
  exact a.mem_essImage_of_toDescentData _ (fun U => hf ⟨op U⟩) (G.isPrestackFor' R hR).fullyFaithful z
    (fun j => (a.mem_localImageSieve_iff z _).mp j.property)

end HodgeAtoms.Stack

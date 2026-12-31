module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_thin
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_chart_pullback_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass

/-!
# The flat chart for the iso-class presheaf of `W0 ×_X h_T`
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Flat chart for the iso-class presheaf of `W0 ×_X h_T`: in the setup of
`finite_inertia_slice_quotient_map_etale_sheaf`, given a representation `B`
of the composite `h_U' ×_X h_T` and `u`-smallness of the isomorphism classes
in each fibre, there is a scheme `V` (an etale atlas of `B.space`) and a
morphism `q : h_V ⟶ P` to the iso-class presheaf `P` of `W0 ×_X h_T`
satisfying the pullback hypothesis of
`Stacks04S6Bridge.isAlgebraicSpace_of_flat_surjective_spaceRep_chart`: every
base change of `q` along a scheme point of `P` is a pullback carrying an
etale surjective scheme atlas whose composite to the base scheme is flat,
locally of finite presentation and surjective. The chart itself need not be
etale. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_chart"]
theorem finiteInertia_sliceQuotientMapEtaleChart (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (f0 : StackInGroupoids.Hom W0 X)
    (η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a')
    (hηiso : ∀ (T : Scheme.{u})
      (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hcompat : ∀ {T : Scheme.{u}} (g : T ⟶ P)
      (hsrc : (R0rep.objOf (ε.hom.app (op T) g)).fst =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).fst)
      (htgt : (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).snd),
      (f0.app ⟨op T⟩).toFunctor.map (R0rep.objOf (ε.hom.app (op T) g)).iso.hom ≫
          (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).fst ≫
          (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hsrc) ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).iso ≪≫
            (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj htgt)).symm).hom) :
    ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
      (B : SpaceRep (a0.vcomp f0) t)
      (hsmall : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
        (CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))),
      ∃ (V : Scheme.{u}) (q : yoneda.obj V ⟶ (isoClassPresheaf
        (fun b : Scheme.{u}ᵒᵖ =>
          CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v)
        (fun b => twoFibreProductMapId.{u, u + 1} f0 t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f0 t v w
          (v ≫ w) rfl))),
        ∀ (T' : Scheme.{u}) (g : yoneda.obj T' ⟶ (isoClassPresheaf
        (fun b : Scheme.{u}ᵒᵖ =>
          CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v)
        (fun b => twoFibreProductMapId.{u, u + 1} f0 t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f0 t v w
          (v ≫ w) rfl))),
          ∃ (A : Scheme.{u}ᵒᵖ ⥤ Type u) (p₁ : A ⟶ yoneda.obj V)
            (p₂ : A ⟶ yoneda.obj T'),
            IsPullback p₁ p₂ q g ∧
            Presieve.IsSheaf Scheme.fppfTopology A ∧
            (∃ (E : Scheme.{u}) (aE : yoneda.obj E ⟶ A),
              MorphismProperty.presheaf @Etale.{u} aE ∧
              MorphismProperty.presheaf @Surjective.{u} aE ∧
              Flat (yoneda.preimage (aE ≫ p₂)) ∧
              LocallyOfFinitePresentation (yoneda.preimage (aE ≫ p₂)) ∧
              Surjective (yoneda.preimage (aE ≫ p₂))) := by
  intro T t B hsmall
  haveI := hsmall
  -- Transported class map into the iso-class presheaf, from the general pullback_rep child
  -- applied with Q the iso-class presheaf and cls = isoClass.
  obtain ⟨cm, -, hg⟩ := finiteInertia_sliceQuotientMapEtaleChartPullbackRep X W0 U' a0 ha0
    ha0surj f0 T t B
    (fun b c d => finiteInertia_sliceQuotientMapEtaleThin X U' P GP W0 a0 R0rep ε
      hεs hεt ha0 ha0surj a' R'rep R' ε' s' t' hε's hε't ι hι hGPs hGPt f0 η hηiso hcompat
      T t b c d)
    (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f0 t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f0 t v w
        (v ≫ w) rfl))
    (fun b c => isoClass _ _ _ c)
    (by intro b y; exact exists_isoClass_eq _ _ _ y)
    (by intro b c d; exact isoClass_eq_iff _ _ _)
    (by
      intro b b' v c
      exact map_isoClass
        (fun {b₁ b₂} v₁ => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v₁)
        (fun b₁ => twoFibreProductMapId.{u, u + 1} f0 t b₁)
        (fun v₁ w₁ => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f0 t v₁ w₁
          (v₁ ≫ w₁) rfl) v c)
  obtain ⟨V, aV, haV⟩ := B.isAlgebraicSpace.exists_etaleAtlas
  refine ⟨V, aV ≫ cm, ?_⟩
  intro T' g
  obtain ⟨c, Srep, e, -, heSnd, hSflat, hSsurj⟩ := hg T' g
  obtain ⟨β, hβ⟩ : ∃ β : Srep.space ⟶ B.space, β = e.hom ≫ pullback.fst cm g := ⟨_, rfl⟩
  have hβcm : β ≫ cm = Srep.toBase ≫ g := by
    rw [hβ]
    calc (e.hom ≫ pullback.fst cm g) ≫ cm = e.hom ≫ pullback.snd cm g ≫ g := by
          simp only [Category.assoc, pullback.condition]
      _ = Srep.toBase ≫ g := by rw [← Category.assoc, heSnd]
  obtain ⟨E, aE, haEet, haEsurj, hEflat, hElfp, hEsurj⟩ :=
    finiteInertia_sliceQuotientMapEtaleChartAtlas aV haV β Srep.toBase
      Srep.isAlgebraicSpace B.isAlgebraicSpace.representableDiagonal hSflat hSsurj
  -- The square over cm, g cut out by e is a pullback square.
  have hbot : CategoryTheory.IsPullback β Srep.toBase cm g := by
    have hA : CategoryTheory.IsPullback e.hom Srep.toBase (pullback.snd cm g)
        (𝟙 (yoneda.obj T')) :=
      CategoryTheory.IsPullback.of_horiz_isIso
        ⟨by rw [heSnd, Category.comp_id]⟩
    have h := hA.paste_horiz (IsPullback.of_hasPullback cm g)
    rwa [← hβ, Category.id_comp] at h
  have hpaste := (IsPullback.of_hasPullback aV β).paste_vert hbot
  have hp2 : pullback.snd aV β ≫ e.hom ≫ pullback.snd cm g =
      pullback.snd aV β ≫ Srep.toBase := by
    simp only [heSnd]
  have heq : aE ≫ pullback.snd aV β ≫ e.hom ≫ pullback.snd cm g =
      aE ≫ pullback.snd aV β ≫ Srep.toBase := by
    simp only [heSnd]
  refine ⟨pullback aV β, pullback.fst aV β,
    pullback.snd aV β ≫ e.hom ≫ pullback.snd cm g, ?_, ?_, E, aE, haEet, haEsurj, ?_, ?_, ?_⟩
  · rw [hp2]
    exact hpaste
  · exact (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).1
      (isSheaf_pullback Scheme.fppfTopology aV β
        (Scheme.fppfTopology.yoneda.obj V).property Srep.isAlgebraicSpace.isSheaf
        B.isAlgebraicSpace.isSheaf)
  · rw [heq]
    exact hEflat
  · rw [heq]
    exact hElfp
  · rw [heq]
    exact hEsurj

end HodgeAtoms.Stack

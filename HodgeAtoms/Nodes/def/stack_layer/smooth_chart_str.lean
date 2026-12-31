module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a map `t` from a scheme `T` to a stack over `B`, the structure map of the
object `t(h)` is `h` followed by the structure map of `t(id_T)`. -/
@[blueprint "HodgeAtoms.Stack.str_schemeStack_app"]
theorem str_schemeStack_app {B : Scheme.{u}} (𝒳 : StackOver B) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ 𝒳.X.toSchPseudofunctor)
    {U : Scheme.{u}} (h : U ⟶ T) :
    𝒳.str ((t.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨h⟩⟩)) =
      h ≫ 𝒳.str ((t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
  have str_eq_of_hom : ∀ {W : Scheme.{u}}
      {x x' : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (_ : x ⟶ x'),
      𝒳.str x = 𝒳.str x' := by
    intro W x x' φ
    exact hom_eq (yoneda.obj B) ((𝒳.toBase.app (.mk (op W))).toFunctor.map φ)
  have str_pullback : ∀ {U W : Scheme.{u}} (f : U ⟶ W)
      (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))),
      𝒳.str ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) =
        f ≫ 𝒳.str x := by
    intro U W f x
    have hnat := (Cat.Hom.toNatIso (𝒳.toBase.naturality f.op.toLoc)).hom.app x
    exact hom_eq (yoneda.obj B) hnat
  let x : (schemeStack T).toSchPseudofunctor.obj (.mk (op U)) :=
    show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨h⟩⟩
  let x₀ : (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) :=
    show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
  have e : x ⟶ ((schemeStack T).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₀ :=
    homOfEq (yoneda.obj T) (Category.comp_id h).symm
  refine (str_eq_of_hom ((t.app (.mk (op U))).toFunctor.map e)).trans ?_
  refine (str_eq_of_hom ((Cat.Hom.toNatIso (t.naturality h.op.toLoc)).hom.app _)).trans ?_
  exact str_pullback h _

/-- Every smooth chart of an algebraic stack that is smooth over `B` has a
source that is smooth over `B`; the chart need not be surjective. -/
@[blueprint "HodgeAtoms.Stack.smooth_str_of_smooth_chart"]
theorem smooth_str_of_smooth_chart {B : Scheme.{u}} (𝒳 : StackOver B)
    (h𝒳 : IsAlgebraicStack 𝒳.X) (smooth𝒳 : IsSmoothOver 𝒳) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ 𝒳.X.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t) :
    Smooth (𝒳.str ((t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) := by
  have _ := h𝒳
  obtain ⟨V, hV⟩ := smooth𝒳
  obtain ⟨R, π, hπsmooth, hπsurj⟩ :=
    SmoothAtlas.atlasPullback_smooth_surj_etale_presentation 𝒳.X V t
  let z := (R.equiv (op π.U)).obj
    (ULift.up (Discrete.mk (π.a.app (op π.U) (𝟙 π.U))))
  let p : π.U ⟶ V.U := z.fst.down.as
  let p' : π.U ⟶ T := z.snd.down.as
  have eW : (V.map.app (.mk (op π.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (π.U ⟶ V.U)) from ⟨⟨p⟩⟩) ⟶
      (t.app (.mk (op π.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (π.U ⟶ T)) from ⟨⟨p'⟩⟩) := z.iso.hom
  have hp'eq : p' = yoneda.preimage (π.a ≫ R.toBase) := by
    have hmap : π.a ≫ R.toBase = yoneda.map p' := by
      apply yonedaEquiv.injective
      change p' = 𝟙 π.U ≫ p'
      exact (Category.id_comp p').symm
    rw [hmap, Functor.preimage_map]
  have hsurj : Surjective p' := by rw [hp'eq]; exact hπsurj
  have hp'smooth : Smooth p' := by rw [hp'eq]; exact hπsmooth
  have hpsmooth : Smooth p := by
    obtain ⟨O', hspace, hswap⟩ :=
      atlas_pair_common_smooth_refinement_chart_projection_swapped_representation
        V.map t R
    obtain ⟨Os, Oa, Oe, Oi, On⟩ := R
    obtain ⟨Os', Oa', Oe', Oi', On'⟩ := O'
    cases hspace
    let Oreversed : SpaceRep t V.map := ⟨Os, Oa', Oe', Oi', On'⟩
    obtain ⟨-, -, hrep⟩ := ht
    obtain ⟨R₂, hR₂⟩ := hrep V.U V.map
    have hO : HoldsViaSome @Smooth Oreversed.toBase :=
      (representation_invariance (Or.inl rfl) R₂ Oreversed).mp hR₂
    have hEvery : HoldsViaEvery @Smooth Oreversed.toBase :=
      (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
        Oreversed.isAlgebraicSpace Oreversed.toBase).mp hO
    have hpi := hEvery π
    have hmap : π.a ≫ Oreversed.toBase = yoneda.map p := by
      apply yonedaEquiv.injective
      have h1 := hswap (op π.U) (π.a.app (op π.U) (𝟙 π.U))
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V.U) (op π.U)
        ((Oe' (op π.U)).obj
          (ULift.up (Discrete.mk (π.a.app (op π.U) (𝟙 π.U))))).snd = 𝟙 π.U ≫ p
      rw [← h1]
      exact (Category.id_comp p).symm
    rw [hmap, Functor.preimage_map] at hpi
    exact hpi
  have hcomp : p' ≫ 𝒳.str ((t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      p ≫ 𝒳.str ((V.map.app (.mk (op V.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V.U ⟶ V.U)) from ⟨⟨𝟙 V.U⟩⟩)) := by
    rw [← str_schemeStack_app 𝒳 t p', ← str_schemeStack_app 𝒳 V.map p]
    exact (hom_eq (yoneda.obj B) ((𝒳.toBase.app (.mk (op π.U))).toFunctor.map eW)).symm
  have hcompSmooth : Smooth (p' ≫ 𝒳.str ((t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) := by
    rw [hcomp]
    infer_instance
  have hLFPcomp : LocallyOfFinitePresentation
      (p' ≫ 𝒳.str ((t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) := by
    infer_instance
  have hLFP := (locallyOfFinitePresentation_iff_comp_of_smooth_of_surjective p' _).2 hLFPcomp
  exact Smooth.of_comp_surjective p' _

end HodgeAtoms.Stack

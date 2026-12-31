module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Smoothness over the base does not depend on the smooth atlas

New-layer restatement (any base scheme `S`, any universe `u`) of the old node
`…smooth_artin_stack_definition.smooth_over_c_independence` (stated there for Artin stacks over
`Spec ℂ` at universe 0).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic stack `𝒳` over a scheme `S`, some smooth atlas `h_U ⟶ 𝒳` has `U` smooth over
`S` (that is, `𝒳` is smooth over `S`) if and only if every smooth atlas does, where `U ⟶ S` is the
structure map of the object of `𝒳` over `U` that the atlas map sends `id_U` to. -/
@[blueprint "def.stack_layer.users.prestable_curves.smooth_over_c_independence"]
theorem isSmoothOver_iff_forall_atlas {S : Scheme.{u}} (𝒳 : StackOver S)
    (h𝒳 : IsAlgebraicStack 𝒳.X) :
    IsSmoothOver 𝒳 ↔ ∀ A : SmoothAtlas 𝒳.X.toSchPseudofunctor,
      Smooth (𝒳.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := by
  constructor
  · intro h𝒳smooth A
    obtain ⟨V, hV⟩ := h𝒳smooth
    obtain ⟨R, π, hπsmooth, hπsurj⟩ :=
      SmoothAtlas.atlasPullback_smooth_surj_etale_presentation 𝒳.X V A.map
    obtain ⟨p, p', eW, hcomma, hpSmooth, hp'Smooth⟩ :=
      atlas_pair_common_smooth_refinement_chart_smoothness h𝒳 V A R π
    have hp'eq : p' = yoneda.preimage (π.a ≫ R.toBase) := by
      have hmap : π.a ≫ R.toBase = yoneda.map p' := by
        apply yonedaEquiv.injective
        change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op π.U)
          ((R.equiv (op π.U)).obj
            (ULift.up (Discrete.mk (π.a.app (op π.U) (𝟙 π.U))))).snd = 𝟙 π.U ≫ p'
        rw [hcomma]
        exact (Category.id_comp p').symm
      rw [hmap, Functor.preimage_map]
    have hsurj : Surjective p' := by rw [hp'eq]; exact hπsurj
    have str_eq_of_hom : ∀ {T : Scheme.{u}}
        {x x' : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} (φ : x ⟶ x'),
        𝒳.str x = 𝒳.str x' := by
      intro T x x' φ
      exact hom_eq (yoneda.obj S) ((𝒳.toBase.app (.mk (op T))).toFunctor.map φ)
    have str_pullback : ∀ {U W : Scheme.{u}} (f : U ⟶ W)
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))),
        𝒳.str ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) =
          f ≫ 𝒳.str x := by
      intro U W f x
      have hnat := (Cat.Hom.toNatIso (𝒳.toBase.naturality f.op.toLoc)).hom.app x
      exact hom_eq (yoneda.obj S) hnat
    have str_atlasMap : ∀ (B : SmoothAtlas 𝒳.X.toSchPseudofunctor) (T : Scheme.{u})
        (h : T ⟶ B.U),
        𝒳.str ((B.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ B.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr B := by
      intro B T h
      let x : (schemeStack B.U).toSchPseudofunctor.obj (.mk (op T)) :=
        show ULift.{u + 1} (Discrete (T ⟶ B.U)) from ⟨⟨h⟩⟩
      let x₀ : (schemeStack B.U).toSchPseudofunctor.obj (.mk (op B.U)) :=
        show ULift.{u + 1} (Discrete (B.U ⟶ B.U)) from ⟨⟨𝟙 B.U⟩⟩
      have e : x ⟶ ((schemeStack B.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj x₀ :=
        homOfEq (yoneda.obj B.U) (Category.comp_id h).symm
      refine (str_eq_of_hom ((B.map.app (.mk (op T))).toFunctor.map e)).trans ?_
      refine (str_eq_of_hom ((Cat.Hom.toNatIso (B.map.naturality h.op.toLoc)).hom.app _)).trans ?_
      exact str_pullback h _
    have hcomp : p' ≫ 𝒳.atlasStr A = p ≫ 𝒳.atlasStr V := by
      rw [← str_atlasMap A π.U p', ← str_eq_of_hom eW.hom, str_atlasMap V π.U p]
    have : Smooth p' := hp'Smooth
    have : Surjective p' := hsurj
    have hcompSmooth : Smooth (p' ≫ 𝒳.atlasStr A) := by
      rw [hcomp]
      have : Smooth (𝒳.atlasStr V) := hV
      have : Smooth p := hpSmooth
      infer_instance
    have hLFPcomp : LocallyOfFinitePresentation (p' ≫ 𝒳.atlasStr A) := by
      rw [hcomp]
      have : Smooth (𝒳.atlasStr V) := hV
      have : Smooth p := hpSmooth
      infer_instance
    have hLFP : LocallyOfFinitePresentation (𝒳.atlasStr A) :=
      (locallyOfFinitePresentation_iff_comp_of_smooth_of_surjective p'
        (𝒳.atlasStr A)).2 hLFPcomp
    have : LocallyOfFinitePresentation (𝒳.atlasStr A) := hLFP
    have : Smooth (p' ≫ 𝒳.atlasStr A) := hcompSmooth
    exact Smooth.of_comp_surjective p' (𝒳.atlasStr A)
  · intro h
    obtain ⟨A₀⟩ := h𝒳.nonempty_smoothAtlas
    exact ⟨A₀, h A₀⟩

end HodgeAtoms.Stack

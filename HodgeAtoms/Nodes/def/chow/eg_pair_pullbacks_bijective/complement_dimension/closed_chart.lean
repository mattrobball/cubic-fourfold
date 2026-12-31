module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import Mathlib.Topology.KrullDimension

/-! # Charts of closed substacks

An étale surjective atlas of a stack restricts to an étale surjective atlas of a closed substack,
through a closed immersion of schemes that is compatible with the map to the base. It follows that
the dimension of an integral closed substack of a closed substack `Z` is bounded by the dimension
of the part of the atlas lying over a set that contains the image of `Z`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An étale surjective atlas `a : h_U ⟶ Y` restricts to an étale surjective atlas of a closed
substack `Z` of `Y` by a closed subscheme `j : V ⟶ U`, and the point of `Z` over `V` has structure
morphism `j` followed by that of `a`. -/
theorem closedSubstack_exists_closed_chart {B : Scheme.{u}} (Y : StackOver B)
    (Z : ClosedSubstack Y.X) {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) Y.X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    ∃ (V : Scheme.{u}) (j : V ⟶ U) (b : StackInGroupoids.Hom (schemeStack V) Z.toStack),
      AlgebraicGeometry.IsClosedImmersion j ∧
      IsRepresentableWith (HoldsViaSome @Etale) b ∧
      IsRepresentableWith (HoldsViaSome @Surjective) b ∧
      ∃ y : Y.X.toSchPseudofunctor.obj ⟨op V⟩, Z.objects.prop ⟨op V⟩ y ∧
        Y.str y = j ≫ Y.str ((a.app ⟨op U⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
  letI : Z.objects.IsClosedUnderIsomorphisms := Z.isClosedUnderIsomorphisms
  letI : Z.objects.IsClosedUnderMapObj := Z.isClosedUnderMapObj
  obtain ⟨R, hR⟩ := IsClosedImmersion.exists_spaceRep (X := Z.toStack) (Y := Y.X)
    (i := Z.objects.ι) Z.isClosedImmersion U a
  let V := hR.rep.pullback (𝟙 (yoneda.obj U))
  let j := hR.rep.snd (𝟙 (yoneda.obj U))
  have pb : IsPullback (hR.rep.fst (𝟙 (yoneda.obj U))) (yoneda.map j)
      R.toBase (𝟙 (yoneda.obj U)) := hR.rep.isPullback (𝟙 (yoneda.obj U))
  let e : yoneda.obj V ≅ R.space :=
    pb.isoIsPullback R.space (yoneda.obj U) (IsPullback.id_horiz R.toBase)
  have he : e.hom ≫ R.toBase = yoneda.map j :=
    pb.isoIsPullback_hom_snd R.space (yoneda.obj U) (IsPullback.id_horiz R.toBase)
  obtain ⟨b, hstr, hb⟩ := IntegralSubstack.fullSubstack_pullback_atlas (Z := Y)
    Z.objects Z.isStack a j R e.symm he
  let y : Z.objects.fullsubcategory.obj ⟨op V⟩ := (b.app ⟨op V⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)
  exact ⟨V, j, b, hR.property_snd (𝟙 (yoneda.obj U)), hb (HoldsViaSome @Etale) ha,
    hb (HoldsViaSome @Surjective) hs, y.obj, y.property, hstr⟩

/-- Let `Z₀` be a closed substack of `V` whose points map into a set `C` of points of a scheme `E`
under `τ : V ⟶ h_E`, and let `e : h_U ⟶ V` be an étale surjective atlas. Every integral closed
substack of `Z₀` has dimension at most that of the part of `U` lying over `C`. -/
theorem integralClosedSubstack_dimension_le_of_range {B E : Scheme.{u}} (V : StackOver B)
    (τ : StackInGroupoids.Hom V.X (schemeStack E)) (Z₀ : ClosedSubstack V.X) (C : Set E)
    (hC : ∀ (T : Scheme.{u}) (y : V.X.toSchPseudofunctor.obj ⟨op T⟩), Z₀.objects.prop ⟨op T⟩ y →
      Set.range (StackOver.str (⟨V.X, τ⟩ : StackOver E) y).base ⊆ C)
    {U : Scheme.{u}} (e : StackInGroupoids.Hom (schemeStack U) V.X)
    (he : IsRepresentableWith (HoldsViaSome @Etale) e)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) e)
    (W : IntegralSubstack.IntegralClosedSubstack (Z₀.toStackOver V)) (g : U ⟶ E)
    (hg : StackOver.str (⟨V.X, τ⟩ : StackOver E) ((e.app ⟨op U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = g) :
    W.dimension ≤ topologicalKrullDim (g.base ⁻¹' C : Set U) := by
  obtain ⟨V₀, j₀, b₀, hj₀, hb₀, hs₀, y, hy, hstr⟩ :=
    closedSubstack_exists_closed_chart (⟨V.X, τ⟩ : StackOver E) Z₀ e he hs
  obtain ⟨V₁, j₁, b₁, hj₁, hb₁, hs₁, -⟩ :=
    closedSubstack_exists_closed_chart (Z₀.toStackOver V) W.W b₀ hb₀ hs₀
  have hdim := W.dimension_eq_atlas V₁ b₁ hb₁ hs₁
  have hr := hC V₀ y hy
  rw [hstr, hg] at hr
  have hmem : ∀ x : V₁, (j₁ ≫ j₀).base x ∈ (g.base ⁻¹' C : Set U) :=
    fun x => hr ⟨j₁.base x, rfl⟩
  have hemb : Topology.IsEmbedding (j₁ ≫ j₀).base := (j₁ ≫ j₀).isClosedEmbedding.isEmbedding
  rw [← hdim]
  exact (hemb.codRestrict _ hmem).isInducing.topologicalKrullDim_le

end HodgeAtoms.Stack

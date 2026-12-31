module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_algebraic_stack_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import StacksFrontier.AlgebraicGeometry.Spaces.PointsOpenEmbedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.RelativeConditions
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.VanishingLocusTopCycle
import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Transport
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PointsOfFiniteType
import StacksFrontier.AlgebraicGeometry.Spaces.PrimeResidueFieldSite
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.More.UnibranchIdentityArrow

/-!
# The weight inclusion sends the generic point to the generic point of the attached subspace

Left-arrow step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one`:
let `X` be a stack over `Spec K`, `MX` an algebraic space over `Spec K` with a morphism
`πX : X ⟶ MX`, `X'` a good algebraic space over a dimension situation `D` identified by `αX`
with the restriction of `MX` to the big fppf site of `D`, and `eX` a homeomorphism from the stack
points of `X` to the points of `X'` pinned to `πX` on field-valued points (`repX`). For an integral
closed substack `W` of `X`, an integral closed subspace `U` of `X'` whose point set is the closure
of the image of the points of `W` under `eX`, a morphism `jX` from the selected coarse space of `W`
to `MX` with `πW` followed by `jX` isomorphic to the inclusion of `W` followed by `πX`, the whole
integral closed subspace `Z` of the restriction of the selected coarse space, and an integral
scheme chart `jA` of the site that is a representable open immersion of dense image into the
selected coarse space, the restriction of `jX` followed by `αX` sends the ambient generic point
of `Z` to the ambient generic point of `U`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- The restriction of the weight inclusion `jX`, followed by `αX`, sends the ambient generic
point of the whole restricted selected coarse space of `W` to the ambient generic point of the
subspace attached to `W`: see the file docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one.weight_inclusion_generic_point"]
theorem weightInclusionGenericPoint {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {X' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sX' : X' ⟶ D.space) (hX' : D.IsGood sX')
    {MX : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
      (Spec (CommRingCat.of K)))}
    (πX : StackOver.Hom X (StackOver.ofAlgSpace MX))
    (qMX : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left ⟶
      yoneda.obj D.base)
    (αX : (StacksBridge.spaceRestriction D.site D.base D.base_mem
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor ≅ X')
    (eX : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem X'))
    (repX : ∀ (κ : Type u) [Field κ]
        (hκ : D.site.Contains (Spec (CommRingCat.of κ)))
        (hκspec : IsSpecOfField (Spec (CommRingCat.of κ)))
        (x : X.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of κ))⟩),
      eX (StackPoints.mk ⟨Spec (CommRingCat.of κ), hκspec, x⟩) =
        Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
          (StacksBridge.spaceRestriction D.site D.base D.base_mem
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor
          αX.hom
          (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.«class» D.site D.base D.base_mem
            (StacksBridge.spaceRestriction D.site D.base D.base_mem
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor
            ⟨κ, hκ,
              qMX.app _
                (pt MX.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x)),
              ⟨pt MX.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x),
                (StacksBridge.mem_spaceRestriction_iff D.site D.base D.base_mem
                  (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX _ _).2
                  rfl⟩⟩))
    (W : IntegralClosedSubstack X)
    (U : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X')
    (hU : Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X' U.subspace =
      closure (⇑eX '' Set.range (HodgeAtoms.Stack.stackPointsMap (W.W.inclusionOver X).left)))
    (jX : (selectedCoarseDenseAffineOpen X W).1.left ⟶ MX.left)
    (hjX : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen X W).2.1.left.vcomp (ofPresheafHom jX.hom))
      ((W.W.inclusionOver X).left.vcomp πX.left)))
    (Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem
      (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
          (selectedCoarseDenseAffineOpen X W).1.left) (jX.hom ≫ qMX)).toFunctor)
    (hZ : Z.subspace = ⊤)
    {A : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] (hA : D.site.Contains A)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X W).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA) (hdA : DenseRange (Points.map jA)) :
    Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
        (StacksBridge.spaceRestriction D.site D.base D.base_mem
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
            (selectedCoarseDenseAffineOpen X W).1.left) (jX.hom ≫ qMX)).toFunctor
        (StacksBridge.spaceRestrictionMap jX.hom rfl ≫ αX.hom)
        (Z.ambientGenericPoint D.site D.base D.base_mem) =
      U.ambientGenericPoint D.site D.base D.base_mem := by
  classical
  have hX'alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace D.site D.base D.base_mem X' := hX'.1
  have hX'dec : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem X' :=
    Stacks.AlgebraicGeometry.Space.isDecentSpace_of_isGood D sX' hX'
  haveI : T0Space (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem X') :=
    Stacks.AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace D.site D.base
      D.base_mem hX'alg hX'dec
  have halgTop : Stacks.AlgebraicGeometry.IsAlgebraicSpace D.site D.base D.base_mem
      Z.subspace.toFunctor := Z.isClosedSubspace.1
  rw [hZ] at halgTop
  have hdecTop : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem
      Z.subspace.toFunctor := Z.isIntegralSpace.isDecentSpace
  rw [hZ] at hdecTop
  have eTop : (⊤ : CategoryTheory.Subfunctor
        (StacksBridge.spaceRestriction D.site D.base D.base_mem
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
            (selectedCoarseDenseAffineOpen X W).1.left)
          (jX.hom ≫ qMX)).toFunctor).toFunctor ≅
      (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
          (selectedCoarseDenseAffineOpen X W).1.left)
        (jX.hom ≫ qMX)).toFunctor :=
    CategoryTheory.asIso (⊤ : CategoryTheory.Subfunctor
      (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
          (selectedCoarseDenseAffineOpen X W).1.left)
        (jX.hom ≫ qMX)).toFunctor).ι
  have hSWalg : Stacks.AlgebraicGeometry.IsAlgebraicSpace D.site D.base D.base_mem
      (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
          (selectedCoarseDenseAffineOpen X W).1.left)
        (jX.hom ≫ qMX)).toFunctor :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_of_iso D.site D.base D.base_mem eTop halgTop
  have hSWdec : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base
      D.base_mem (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
          (selectedCoarseDenseAffineOpen X W).1.left)
        (jX.hom ≫ qMX)).toFunctor :=
    Stacks.AlgebraicGeometry.Space.isDecentSpace_of_iso D.site D.base D.base_mem eTop hdecTop
  haveI := Stacks.AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace D.site
    D.base D.base_mem hSWalg hSWdec
  have hgenZ : IsGenericPoint (Z.ambientGenericPoint D.site D.base D.base_mem) Set.univ := by
    have h := Z.isGenericPoint_ambientGenericPoint D.site D.base D.base_mem hSWalg
    rw [hZ, Stacks.AlgebraicGeometry.Space.subspacePointSet_top] at h
    exact h
  haveI : PreirreducibleSpace (Stacks.AlgebraicGeometry.Space.points D.site
      D.base D.base_mem (StacksBridge.spaceRestriction D.site D.base
        D.base_mem
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
          (selectedCoarseDenseAffineOpen X W).1.left)
        (jX.hom ≫ qMX)).toFunctor) :=
    ⟨hgenZ.isIrreducible.isPreirreducible⟩
  obtain ⟨c, hcOpen, hcSect⟩ := StacksBridge.exists_openChart_spaceRestriction
    D.site D.base D.base_mem (jX.hom ≫ qMX) hA jA hjA
  let Cobj := Stacks.AlgebraicGeometry.siteObject D.site D.base D.base_mem hA
    (yoneda.preimage (jA ≫ (jX.hom ≫ qMX)))
  let ξA : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem (yoneda.obj Cobj) :=
    (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base D.base_mem Cobj).symm
      (genericPoint A)
  have ha : IsGenericPoint ξA Set.univ := by
    have h2 := (genericPoint_spec (α := A)).image
      (f := ⇑(Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site
        D.base D.base_mem Cobj).symm)
      (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base
        D.base_mem Cobj).symm.continuous
    simpa using h2
  have hSWalg' : Stacks.AlgebraicGeometry.IsAlgebraicSpace D.site D.base
      D.base_mem (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (selectedCoarseDenseAffineOpen X W).1.left.obj
        (jX.hom ≫ qMX)).toFunctor := hSWalg
  have hSWdec' : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base
      D.base_mem (StacksBridge.spaceRestriction D.site D.base D.base_mem
        (selectedCoarseDenseAffineOpen X W).1.left.obj
        (jX.hom ≫ qMX)).toFunctor := hSWdec
  haveI := Stacks.AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace D.site
    D.base D.base_mem hSWalg' hSWdec'
  haveI : PreirreducibleSpace (Stacks.AlgebraicGeometry.Space.points D.site
      D.base D.base_mem (StacksBridge.spaceRestriction D.site D.base
        D.base_mem (selectedCoarseDenseAffineOpen X W).1.left.obj
        (jX.hom ≫ qMX)).toFunctor) :=
    ⟨hgenZ.isIrreducible.isPreirreducible⟩
  have hchart : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem _ c ξA =
      Z.ambientGenericPoint D.site D.base D.base_mem :=
    Stacks.IsGenericPoint.map_eq_of_isOpenEmbedding
      (Stacks.AlgebraicGeometry.Space.isOpenEmbedding_pointsMap D.site D.base
        D.base_mem c hcOpen) ha hgenZ
  -- The residue-field representative at the generic point of `A`, mapped by `c`.
  let rA := Stacks.AlgebraicGeometry.Space.schemePointRepresentative D.site D.base
    D.base_mem Cobj (genericPoint A)
  have hclass_rA : rA.class D.site D.base D.base_mem (yoneda.obj Cobj) = ξA := by
    have h := Stacks.AlgebraicGeometry.Space.class_schemePointRepresentative_pointsToScheme
      D.site D.base D.base_mem Cobj ξA
    have hpt : Stacks.AlgebraicGeometry.Space.pointsToScheme D.site D.base D.base_mem
        Cobj ξA = genericPoint A := by
      rw [← Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply]
      exact Homeomorph.apply_symm_apply _ _
    rw [hpt] at h
    exact h
  let p0 := Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map D.site D.base
    D.base_mem (yoneda.obj Cobj) c rA
  have hclass_p0 : p0.class D.site D.base D.base_mem _ =
      Z.ambientGenericPoint D.site D.base D.base_mem := by
    have h := Stacks.AlgebraicGeometry.Space.pointsMap_class D.site D.base D.base_mem
      (yoneda.obj Cobj) c rA
    rw [hclass_rA, hchart] at h
    exact h.symm
  have hm0 : p0.value.1 = jA.app _
      (A.fromSpecResidueField (genericPoint A)) := by
    have h := hcSect (Opposite.op rA.siteObject) rA.value
    rw [Stacks.AlgebraicGeometry.Space.toScheme_map_schemePointRepresentative_value] at h
    exact h
  -- Dominate `p0` by its base change to the algebraic closure of its residue field.
  let φκ : Spec (CommRingCat.of (AlgebraicClosure p0.carrier)) ⟶
      Spec (CommRingCat.of p0.carrier) :=
    Spec.map (CommRingCat.ofHom (algebraMap p0.carrier
      (AlgebraicClosure p0.carrier)))
  have hκ : D.site.Contains (Spec (CommRingCat.of (AlgebraicClosure p0.carrier))) :=
    D.site.contains_spec_algebraicClosure p0.contained
  let hm : (Over.mk (⟨φκ ≫ p0.toBase⟩ : D.site.obj hκ ⟶ D.site.obj
        D.base_mem) : Stacks.AlgebraicGeometry.BigFppfOver D.site D.base
        D.base_mem) ⟶ p0.siteObject :=
    Over.homMk (⟨φκ⟩ : D.site.obj hκ ⟶ D.site.obj p0.contained) (by ext; rfl)
  let pκ : Stacks.AlgebraicGeometry.Space.FieldValuedPoint D.site D.base
      D.base_mem _ := {
    carrier := AlgebraicClosure p0.carrier
    contained := hκ
    toBase := φκ ≫ p0.toBase
    value := ((StacksBridge.spaceRestriction D.site D.base D.base_mem
      (selectedCoarseDenseAffineOpen X W).1.left.obj
      (jX.hom ≫ qMX)).toFunctor).map hm.op p0.value }
  have hdom : Stacks.AlgebraicGeometry.Space.FieldValuedPoint.Dominates D.site
      D.base D.base_mem _ pκ p0 := ⟨hm, rfl⟩
  have hclassκ : pκ.class D.site D.base D.base_mem _ =
      Z.ambientGenericPoint D.site D.base D.base_mem := by
    rw [Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_of_dominates
      D.site D.base D.base_mem pκ p0 hdom]
    exact hclass_p0
  have hmκ : pκ.value.1 =
      ((selectedCoarseDenseAffineOpen X W).1.left.obj).map φκ.op p0.value.1 := rfl
  -- Lift the algebraic-closure section to `W` along the coarse map `πW`.
  have hCoarseGeo : IsGeometricPointBijection (W.W.toStackOver X).X
      (selectedCoarseDenseAffineOpen X W).1.left
      (selectedCoarseDenseAffineOpen X W).2.1.left :=
    (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.1.2
  obtain ⟨xW, hxW⟩ := hCoarseGeo.exists_obj (AlgebraicClosure p0.carrier)
    pκ.value.1
  -- The TauCeti point of the selected coarse space at the generic point of `A`.
  have hψcont : Continuous (schemePoint A) := by
    have h : Continuous (fun y : A => Points.map (𝟙 (yoneda.obj A))
        (schemePoint A y)) :=
      continuous_iSup_rng (i := A) (continuous_iSup_rng
        (i := 𝟙 (yoneda.obj A)) continuous_coinduced_rng)
    simpa only [pointsMap_id] using h
  have hfield : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let e : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  have hψsurj : Function.Surjective (schemePoint A) := by
    intro t
    induction t using Points.ind with
    | mk a =>
      obtain ⟨K, hK, ⟨eK⟩⟩ := a.isSpecOfField
      let _ := hK.toField
      let e : a.S ≅ Spec (CommRingCat.of K) := eK
      let f : Spec (CommRingCat.of K) ⟶ A := e.inv ≫ a.x
      obtain ⟨hsuba, hnea⟩ := hfield a.isSpecOfField
      letI := hnea
      letI := hsuba
      refine ⟨f (IsLocalRing.closedPoint K), ?_⟩
      rw [schemePoint_eq]
      apply Points.sound
      refine ⟨a.S, a.isSpecOfField, e.hom ≫ Spec.map
        (AlgebraicGeometry.Scheme.descResidueField
          (AlgebraicGeometry.Scheme.stalkClosedPointTo f)), 𝟙 a.S, ?_⟩
      have hmor : (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField
            (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
          A.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = a.x := by
        calc (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField
              (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
              A.fromSpecResidueField (f (IsLocalRing.closedPoint K))
            = e.hom ≫ (Spec.map (AlgebraicGeometry.Scheme.descResidueField
                (AlgebraicGeometry.Scheme.stalkClosedPointTo f)) ≫
                A.fromSpecResidueField (f (IsLocalRing.closedPoint K))) :=
              Category.assoc _ _ _
          _ = e.hom ≫ f := by
              rw [AlgebraicGeometry.Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
          _ = a.x := by
              show e.hom ≫ e.inv ≫ a.x = _
              rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      show (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField
          (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
          A.fromSpecResidueField (f (IsLocalRing.closedPoint K)) =
        𝟙 a.S ≫ a.x
      rw [Category.id_comp]
      exact hmor
  have htη : IsGenericPoint (schemePoint A (genericPoint A)) Set.univ := by
    have h := (genericPoint_spec (α := A)).image hψcont
    have hrange : Set.range (schemePoint A) = Set.univ :=
      Set.range_eq_univ.mpr hψsurj
    simpa [Set.image_univ, hrange] using h
  have hgenMW : IsGenericPoint (Points.map jA
      (schemePoint A (genericPoint A))) Set.univ := by
    have h := htη.image (pointsMap_continuous jA)
    simpa [Set.image_univ, hdA.closure_range] using h
  -- The same TauCeti point, over the algebraic closure.
  have hτeq : Points.mk ⟨Spec (CommRingCat.of (AlgebraicClosure p0.carrier)),
        IsSpecOfField.ofSpec _ (Field.toIsField _), pκ.value.1⟩ =
      Points.map jA (schemePoint A (genericPoint A)) := by
    rw [schemePoint_eq, Points.map_mk, hmκ, hm0]
    apply Points.sound
    exact ⟨Spec (CommRingCat.of (AlgebraicClosure p0.carrier)),
      IsSpecOfField.ofSpec _ (Field.toIsField _), 𝟙 _, φκ,
      by simp <;> rfl⟩
  -- Transport genericity to `W` along the coarse point homeomorphism.
  have hZW : IsDeligneMumford (W.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X) :=
    ⟨(selectedCoarseDenseAffineOpen X W).2.2.2.2.1,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.1,
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.1⟩
  obtain ⟨eW, heW⟩ := coarseMap_pointsHomeomorph hZW
    (selectedCoarseDenseAffineOpen X W).1
    (selectedCoarseDenseAffineOpen X W).2.1
    (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.1
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (W.W.toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let ηW : dmFiniteTypeProperStacks.points (W.W.toStackOver X).X :=
    Quot.mk _ ⟨Spec (CommRingCat.of (AlgebraicClosure p0.carrier)),
      IsSpecOfField.ofSpec _ (Field.toIsField _), xW⟩
  have hgenW : IsGenericPoint ηW Set.univ := by
    have h1 : eW ηW = Points.mk ⟨Spec (CommRingCat.of
        (AlgebraicClosure p0.carrier)),
        IsSpecOfField.ofSpec _ (Field.toIsField _), pκ.value.1⟩ := by
      have h := heW ⟨Spec (CommRingCat.of (AlgebraicClosure p0.carrier)),
        IsSpecOfField.ofSpec _ (Field.toIsField _), xW⟩
      rw [hxW] at h
      exact h
    have h2 : IsGenericPoint (eW ηW) Set.univ := by
      rw [h1, hτeq]
      exact hgenMW
    have h3 := h2.image eW.symm.continuous
    simpa using h3
  -- Compare sections along the modification `hjX`.
  have hsec : jX.hom.app (Opposite.op (Spec (CommRingCat.of
        (AlgebraicClosure p0.carrier)))) pκ.value.1 =
      pt MX.left.obj (((πX.left.app (⟨Opposite.op (Spec (CommRingCat.of
        (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
        (((W.W.inclusionOver X).left.app (⟨Opposite.op (Spec
          (CommRingCat.of (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
          xW))) := by
    rw [← hxW]
    have heq := strongTrans_eq_of_modification_ofAlgSpace hjX
    have h := congrArg (fun η => pt MX.left.obj
      ((η.app (⟨Opposite.op (Spec (CommRingCat.of
        (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj xW)) heq
    convert h using 1 <;> rfl
  -- The base point of the restricted `pκ` agrees with the representative formula.
  have htoBase : pκ.toBase = (qMX.app (Opposite.op (Spec (CommRingCat.of
        (AlgebraicClosure p0.carrier)))) (pt MX.left.obj
        (((πX.left.app (⟨Opposite.op (Spec (CommRingCat.of
          (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
          (((W.W.inclusionOver X).left.app (⟨Opposite.op (Spec
            (CommRingCat.of (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
            xW))))) := by
    have hmem := (StacksBridge.mem_spaceRestriction_iff D.site D.base
      D.base_mem _ _ _ pκ.value.1).mp pκ.value.2
    have h1 : (jX.hom ≫ qMX).app _ pκ.value.1 = pκ.toBase := hmem
    have h2 : (jX.hom ≫ qMX).app _ pκ.value.1 =
        qMX.app _ (pt MX.left.obj
          (((πX.left.app (⟨Opposite.op (Spec (CommRingCat.of
            (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
            (((W.W.inclusionOver X).left.app (⟨Opposite.op (Spec
              (CommRingCat.of (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
              xW)))) := by
      rw [NatTrans.comp_app, types_comp_apply]
      congr 1
    exact h1.symm.trans h2
  -- Hence the restricted class in `MX` agrees with the `repX` representative.
  let qκ : Stacks.AlgebraicGeometry.Space.FieldValuedPoint D.site D.base
      D.base_mem (StacksBridge.spaceRestriction D.site D.base D.base_mem
        MX.left.obj qMX).toFunctor := {
    carrier := AlgebraicClosure p0.carrier
    contained := hκ
    toBase := qMX.app _ (pt MX.left.obj
      (((πX.left.app (⟨Opposite.op (Spec (CommRingCat.of
        (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
        (((W.W.inclusionOver X).left.app (⟨Opposite.op (Spec
          (CommRingCat.of (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
          xW))))
    value := ⟨pt MX.left.obj
      (((πX.left.app (⟨Opposite.op (Spec (CommRingCat.of
        (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
        (((W.W.inclusionOver X).left.app (⟨Opposite.op (Spec
          (CommRingCat.of (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
          xW))), (StacksBridge.mem_spaceRestriction_iff D.site D.base
          D.base_mem _ _ _ _).2 rfl⟩ }
  have hdomκ : Stacks.AlgebraicGeometry.Space.FieldValuedPoint.Dominates D.site
      D.base D.base_mem _ (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map
        D.site D.base D.base_mem _
        (StacksBridge.spaceRestrictionMap jX.hom rfl) pκ) qκ := by
    let fκ : (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map D.site
        D.base D.base_mem _ (StacksBridge.spaceRestrictionMap jX.hom
          rfl) pκ).siteObject ⟶ qκ.siteObject :=
      Over.homMk (⟨𝟙 (Spec (CommRingCat.of
        (AlgebraicClosure p0.carrier)))⟩ : D.site.obj hκ ⟶ D.site.obj
        hκ) (by ext; simp only [Stacks.AlgebraicGeometry.Space.FieldValuedPoint.siteObject]; show (𝟙 _) ≫ qκ.toBase = pκ.toBase; rw [CategoryTheory.Category.id_comp]; exact htoBase.symm)
    refine ⟨fκ, ?_⟩
    apply Subtype.ext
    have hL : ((StacksBridge.spaceRestriction D.site D.base D.base_mem
        MX.left.obj qMX).toFunctor.map fκ.op qκ.value).1 = qκ.value.1 := by
      show MX.left.obj.map (𝟙 _).op qκ.value.1 = qκ.value.1
      simp
    have hR : (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map D.site
        D.base D.base_mem _ (StacksBridge.spaceRestrictionMap jX.hom
          rfl) pκ).value.1 = jX.hom.app _ pκ.value.1 :=
      StacksBridge.spaceRestrictionMap_app jX.hom rfl _ pκ.value
    rw [hL, hR]
    exact hsec.symm
  have hclassSX : (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map D.site
        D.base D.base_mem _
        (StacksBridge.spaceRestrictionMap jX.hom rfl) pκ).class D.site
        D.base D.base_mem _ = qκ.class D.site D.base D.base_mem _ :=
    Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_of_dominates
      D.site D.base D.base_mem _ _ hdomκ
  -- Put the comparison together: the left side is `eX` of the `W`-point.
  have hcomp : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem _
        (StacksBridge.spaceRestrictionMap jX.hom rfl ≫ αX.hom)
        (Z.ambientGenericPoint D.site D.base D.base_mem) =
      eX (stackPointsMap (W.W.inclusionOver X).left ηW) := by
    rw [← hclassκ]
    simp only [Stacks.AlgebraicGeometry.Space.pointsMap_comp, Function.comp_apply]
    rw [Stacks.AlgebraicGeometry.Space.pointsMap_class, hclassSX,
      Stacks.AlgebraicGeometry.Space.pointsMap_class]
    have hrep := repX (AlgebraicClosure p0.carrier) hκ
      (IsSpecOfField.ofSpec _ (Field.toIsField _))
      (((W.W.inclusionOver X).left.app (⟨Opposite.op (Spec
        (CommRingCat.of (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj xW)
    have hmk : stackPointsMap (W.W.inclusionOver X).left ηW =
        Quot.mk _ ⟨Spec (CommRingCat.of (AlgebraicClosure p0.carrier)),
          IsSpecOfField.ofSpec _ (Field.toIsField _),
          (((W.W.inclusionOver X).left.app (⟨Opposite.op (Spec
            (CommRingCat.of (AlgebraicClosure p0.carrier)))⟩)).toFunctor.obj
            xW)⟩ :=
      stackPointsMap_mk _ _ _ _
    exact hrep.symm.trans (congrArg eX hmk).symm
  -- The image point is generic in the closure attached to `W`, hence equals `U`'s.
  obtain ⟨fW, hfWcont, hfW⟩ := stackPoints_map_continuous
    (W.W.inclusionOver X).left
  have hfWeq : fW = stackPointsMap (W.W.inclusionOver X).left := by
    funext t
    obtain ⟨a, rfl⟩ := Quot.exists_rep t
    show fW (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
      stackPointsMap (W.W.inclusionOver X).left (Quot.mk _ ⟨a.S,
        a.isSpecOfField, a.x⟩)
    rw [hfW a, stackPointsMap_mk]
  have hgenLHS : IsGenericPoint (Stacks.AlgebraicGeometry.Space.pointsMap
        D.site D.base D.base_mem _
        (StacksBridge.spaceRestrictionMap jX.hom rfl ≫ αX.hom)
        (Z.ambientGenericPoint D.site D.base D.base_mem))
      (Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base
        D.base_mem X' U.subspace) := by
    rw [hcomp, hU]
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (W.W.toStackOver X).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hcontW : Continuous (stackPointsMap (W.W.inclusionOver X).left) :=
      hfWeq ▸ hfWcont
    have h := hgenW.image (f := ⇑eX ∘
      stackPointsMap (W.W.inclusionOver X).left)
      (eX.continuous.comp hcontW)
    have h2 : IsGenericPoint (eX (stackPointsMap
        (W.W.inclusionOver X).left ηW)) (closure ((⇑eX ∘ stackPointsMap
        (W.W.inclusionOver X).left) '' Set.univ)) := h
    rw [Set.image_univ, Set.range_comp] at h2
    exact h2
  have hgenU := U.isGenericPoint_ambientGenericPoint D.site D.base
    D.base_mem hX'alg
  exact IsGenericPoint.eq hgenLHS hgenU

end HodgeAtoms.Stack

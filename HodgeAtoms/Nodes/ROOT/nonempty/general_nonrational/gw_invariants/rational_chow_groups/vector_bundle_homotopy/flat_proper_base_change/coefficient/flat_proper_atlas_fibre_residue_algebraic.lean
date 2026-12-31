module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_source_unramified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_specializes_image_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_generators_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_residue_of_generators
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The second projection from a representing scheme for the fibre over a
generic field point is locally of finite type, and the residue field at
every point of that scheme is algebraic over the residue field at its
image point in the spectrum of the field: properness and equal dimensions
make the function field of `W` finite over that of `V`, the residue field
at the image in the étale chart is finite over the function field of `W`,
and the unramified map to the product makes the residue field at a point
of `T` algebraic over the corresponding tensor-product residue field.
Step of `flat_proper_atlas_fibre_zero_dim_of_generic`. -/
@[blueprint "flat_proper_atlas_fibre_residue_algebraic"]
theorem flatProperAtlasFibreResidueAlgebraic {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hW : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdim : W.dimension = V.dimension)
    (hV : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X))
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space) (h : T ⟶ U)
    (hh : yoneda.map h = e.hom ≫ R.toSource)
    (hgenT : ∀ t : T, closure {StackPoints.ofScheme aU (h t)} = Set.univ)
    (hne : Nonempty T) :
    LocallyOfFiniteType (yoneda.preimage (e.hom ≫ R.toBase)) ∧
      ∀ t : T,
        letI := ((yoneda.preimage (e.hom ≫ R.toBase)).residueFieldMap t).hom.toAlgebra;
        Algebra.IsAlgebraic
          ((Spec (CommRingCat.of F)).residueField
            ((yoneda.preimage (e.hom ≫ R.toBase)) t))
          (T.residueField t) := by
  classical
  obtain ⟨g, hg1, hg2, hgFU, hgLFT⟩ :=
    flatProperAtlasFibreSourceUnramified W V q hV F rV U aU haU R T e h hh
  haveI : LocallyOfFiniteType g := hgLFT
  haveI hsU := IntegralSubstack.chart_locallyOfFiniteType (W.W.toStackOver S) hW.2.2 U aU haU
  have hLFT2 : LocallyOfFiniteType (yoneda.preimage (e.hom ≫ R.toBase)) := by
    rw [← hg2]
    infer_instance
  refine ⟨hLFT2, fun t => ?_⟩
  rw [← hg2]
  have hpt1 : Limits.pullback.fst
        ((W.W.toStackOver S).str ((aU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
        ((V.W.toStackOver X).str
          ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            (show ULift.{u + 1}
                (Discrete (Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of F))) from
              ⟨⟨𝟙 (Spec (CommRingCat.of F))⟩⟩))) (g t) = h t :=
    congrArg (fun f : T ⟶ U => f t) hg1
  have hpt2 : (g ≫ Limits.pullback.snd
        ((W.W.toStackOver S).str ((aU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
        ((V.W.toStackOver X).str
          ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            (show ULift.{u + 1}
                (Discrete (Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of F))) from
              ⟨⟨𝟙 (Spec (CommRingCat.of F))⟩⟩)))) t =
      yoneda.preimage (e.hom ≫ R.toBase) t :=
    congrArg (fun f : T ⟶ Spec (CommRingCat.of F) => f t) hg2
  let σ : ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd _ _) t)) ≃+*
      ((Spec (CommRingCat.of F)).residueField (yoneda.preimage (e.hom ≫ R.toBase) t)) :=
    ((Spec (CommRingCat.of F)).residueFieldCongr hpt2).commRingCatIsoToRingEquiv
  have hcompid : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id _ := by
    ext a
    exact RingEquiv.apply_symm_apply σ a
  letI : Algebra ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd _ _) t))
      ((Spec (CommRingCat.of F)).residueField (yoneda.preimage (e.hom ≫ R.toBase) t)) :=
    σ.toRingHom.toAlgebra
  letI : Algebra ((Spec (CommRingCat.of F)).residueField (yoneda.preimage (e.hom ≫ R.toBase) t))
      (T.residueField t) :=
    ((yoneda.preimage (e.hom ≫ R.toBase)).residueFieldMap t).hom.toAlgebra
  letI : Algebra ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd _ _) t))
      (T.residueField t) :=
    ((g ≫ Limits.pullback.snd _ _).residueFieldMap t).hom.toAlgebra
  haveI htower : IsScalarTower
      ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd _ _) t))
      ((Spec (CommRingCat.of F)).residueField (yoneda.preimage (e.hom ≫ R.toBase) t))
      (T.residueField t) := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    simp only [RingHom.algebraMap_toAlgebra]
    have hh := congr($(Scheme.Hom.residueFieldMap_congr hg2 t) r)
    rw [CommRingCat.comp_apply] at hh
    exact hh
  apply flatProperAtlasFibreResidueOfGenerators _ _ g hgFU hgLFT t
  intro x
  have hx := flatProperAtlasFibreGeneratorsAlgebraic W V q hW hq hdim hV F rV hgen U aU haU
    R T e h hh hgenT t (((U.residueFieldCongr hpt1).hom) x)
  have hfx : ((g ≫ Limits.pullback.fst _ _).residueFieldMap t).hom x =
      (h.residueFieldMap t).hom (((U.residueFieldCongr hpt1).hom) x) := by
    have hh2 := congr($(Scheme.Hom.residueFieldMap_congr hg1 t) x)
    exact hh2
  rw [hfx]
  obtain ⟨p, hp0, hp⟩ := hx
  refine ⟨p.map σ.symm.toRingHom, ?_, ?_⟩
  · intro hmap0
    apply hp0
    have hh3 := congrArg (Polynomial.map σ.toRingHom) hmap0
    rw [Polynomial.map_map, hcompid, Polynomial.map_id, Polynomial.map_zero] at hh3
    exact hh3
  · calc Polynomial.aeval ((h.residueFieldMap t).hom (((U.residueFieldCongr hpt1).hom) x))
          (p.map σ.symm.toRingHom)
        = Polynomial.aeval ((h.residueFieldMap t).hom (((U.residueFieldCongr hpt1).hom) x))
          ((p.map σ.symm.toRingHom).map (algebraMap _ _)) :=
        (Polynomial.aeval_map_algebraMap _ _ _).symm
      _ = Polynomial.aeval ((h.residueFieldMap t).hom (((U.residueFieldCongr hpt1).hom) x)) p := by
          congr 1
          rw [Polynomial.map_map]
          simp only [RingHom.algebraMap_toAlgebra]
          rw [hcompid, Polynomial.map_id]
      _ = 0 := hp

end HodgeAtoms.Stack

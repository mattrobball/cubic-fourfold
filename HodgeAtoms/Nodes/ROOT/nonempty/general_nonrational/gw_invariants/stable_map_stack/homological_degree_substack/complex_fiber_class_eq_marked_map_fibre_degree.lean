module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_of_parametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute.fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_inclusion_open
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import TauCeti.Topology.Irreducible

public section

open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "complex_fiber_class_eq_marked_map_fibre_degree"]
theorem complexFiberClass_eq_markedMapFibreDegree
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    (S : Over (Spec (.of ℂ))) (n : ℕ)
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj
      (LocallyDiscrete.mk (op S))) (s : ComplexPoint S) :
    complexFiberClass (Over.mk sY) S n ξ s =
      markedMapFibreDegree Y sY n
        (((Stack.markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj ξ) := by
  obtain ⟨p⟩ := complexFiberParametrization_nonempty (Over.mk sY) n ξ s
  let η := (Stack.markedMapPull sY n s).obj ξ
  let V := complexFiberComponents (Over.mk sY) n ξ s
  letI : Fintype (complexFiberComponents (Over.mk sY) n ξ s) :=
    complexFiberComponentsFintype (Over.mk sY) n ξ s
  let g := complexFiberFamilyOf (Over.mk sY) n ξ s p
  refine (complexFiberClass_eq_of_parametrization (Over.mk sY) S n ξ s p).trans ?_
  refine (normalizedComponents_fibreDegree (Over.mk sY) η g ?_).trans
    (congrArg (markedMapFibreDegree Y sY n)
      (Stack.markedMapSlicePseudofunctor_map_obj sY n s ξ).symm)
  apply (stableMapPointNormalizedFactorization_iff ℂ (Over.mk sY) n η V g).mpr
  -- Compare normalization along generic points with normalization along components.
  let ξ' : Stack.MarkedMapObject sY S.hom n := ξ
  let π := ξ'.of.obj.curve.toBase
  let D : Scheme := pullback π s.left
  let ρ : D ⟶ Spec (.of ℂ) := pullback.snd π s.left
  have : PrestableFamily π := ξ'.of.obj.curve.prestableFamily
  have : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s.left))
  have : IsProper ρ := inferInstance
  have hn := prestableFamily_geometricFiber_nodal π ℂ s.left
  have : IsReduced D := hn.1
  obtain ⟨hqc', hqs', hN', -, hbij, hcomp⟩ := generic_point_normalization_geometry ℂ D ρ hn.2.1
  let N' := D.fromGenericPointScheme.normalization
  let ν' := D.fromGenericPointScheme.fromNormalization
  let f := Limits.Sigma.desc fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint
  have hinst := Stack.markedMapFibreNodalAndNormalizationComponents ℂ sY n η
  have hqc : QuasiCompact f := hinst.2.2.2.2.1
  have hqs : QuasiSeparated f := hinst.2.2.2.2.2.1
  let N := f.normalization
  let ν := f.fromNormalization
  have hN : IsNoetherian N := hinst.2.2.2.2.2.2.1 hqc hqs
  obtain ⟨φ, hφ⟩ : ∃ φ : N' ≅ N, φ.hom ≫ ν = ν' :=
    exists_fromGenericPointScheme_normalization_iso D
  let H := Scheme.homeoOfIso φ
  let Z : V → irreducibleComponents N' := fun v => ⟨p.component v, p.component_mem v⟩
  let W : V → irreducibleComponents N := H.irreducibleComponentsEquiv ∘ Z
  have hw : Function.Bijective W :=
    H.irreducibleComponentsEquiv.bijective.comp (p.bijective_component hbij)
  -- The two inclusions into N are open immersions with the same image.
  let U (v : V) := N'.irreducibleComponentOpen (p.component v)
  let ι (v : V) := N.irreducibleComponentι (W v).1 (W v).2
  have hi (v : V) : IsOpenImmersion (ι v) :=
    component_inclusion_open ℂ D ρ (W v).1 (W v).2
  have hr (v : V) : Set.range ((U v).ι ≫ φ.hom) = Set.range (ι v) := by
    have hU : ((U v) : Set N') = p.component v := (hcomp _ (p.component_mem v)).1
    have hι : Set.range (ι v) = (W v).1 := by
      exact (Scheme.IdealSheafData.range_subschemeι
        (I := N.irreducibleComponentIdeal (W v).1 (W v).2)).trans rfl
    rw [hι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, hU]
    exact (Homeomorph.coe_irreducibleComponentsEquiv_apply H (Z v)).symm
  let a (v : V) := IsOpenImmersion.isoOfRangeEq ((U v).ι ≫ φ.hom) (ι v) (hr v)
  have ha (v : V) : (a v).hom ≫ ι v = (U v).ι ≫ φ.hom :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let j (v : V) := p.iso v ≪≫ a v
  have hj (v : V) : (j v).hom ≫ (ι v ≫ ν) = (p.iso v).hom ≫ (U v).ι ≫ ν' := by
    simp only [j, Iso.trans_hom, Category.assoc, reassoc_of% (ha v), hφ]
  have hb (v : V) : (j v).hom ≫ ((ι v ≫ ν) ≫ ρ) = ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) := by
    rw [← Category.assoc, hj, Category.assoc, Category.assoc]
    exact p.iso_over v
  let e (v : V) : Over.mk ((ι v ≫ ν) ≫ ρ) ≅
      Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) :=
    (Over.isoMk (f := Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))))
      (g := Over.mk ((ι v ≫ ν) ≫ ρ)) (j v) (hb v)).symm
  refine ⟨W, hw, e, ?_⟩
  intro v
  refine (complexFiberFamilyOf_left (Over.mk sY) n ξ s p v).trans ?_
  have heq := congrArg (fun k : ℙ(Fin 2; Spec (.of ℂ)) ⟶ D => k ≫ η.of.obj.map ≫ pullback.fst sY (𝟙 _)) (hj v)
  simp only [Category.assoc] at heq ⊢
  exact heq.symm

end HodgeAtoms

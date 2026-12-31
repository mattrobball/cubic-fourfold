module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_base_change
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.finite_type_model_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.finite_type_model_existence
public import Mathlib.AlgebraicGeometry.ResidueField
public import Hironaka.Scheme.ProjectiveBundle.Defs
@[expose] public section
namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Opposite

/-- Pullback to an affine complex scheme admits a finite-type model. For any test morphism
and any two finite-type models of the pullback, the pulled-back degree loci agree. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent"]
theorem arbitraryBaseDescent
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY] (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
    (U : Over (Spec (.of ℂ))) (i : U ⟶ S) :
    (IsAffine U.left →
      Nonempty (Stack.FiniteTypeModelData sY n U
        (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ))) ∧
    (∀ (m₀ m₁ : Stack.FiniteTypeModelData sY n U
      (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)),
      Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ γ U i m₀ =
        Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ γ U i m₁) := by
  let F := Stack.markedMapSlicePseudofunctor sY n
  let x := (F.map i.op.toLoc).toFunctor.obj ξ
  constructor
  · intro hU
    let : IsAffine U.left := hU
    let A := Γ(U.left, ⊤)
    let baseMap : CommRingCat.of ℂ ⟶ CommRingCat.of A :=
      Spec.preimage (U.left.isoSpec.inv ≫ U.hom)
    let : Algebra ℂ A := baseMap.hom.toAlgebra
    let V : Over (Spec (.of ℂ)) :=
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    have hV : V.hom = U.left.isoSpec.inv ≫ U.hom := Spec.map_preimage _
    let e : U ≅ V := Over.isoMk U.left.isoSpec (by rw [hV]; simp)
    obtain ⟨m⟩ :=
      Stack.exists_finite_type_model ℂ Y sY n A ((F.map e.inv.op.toLoc).toFunctor.obj x)
    refine ⟨{
      T := m.T
      finiteType := m.finiteType
      eta := m.eta
      phi := e.hom ≫ m.phi
      theta := ?_
    }⟩
    have hComp : e.inv.op.toLoc ≫ e.hom.op.toLoc = 𝟙 (LocallyDiscrete.mk (op U)) := by
      change (e.hom ≫ e.inv).op.toLoc = (𝟙 U).op.toLoc
      rw [e.hom_inv_id]
    exact
      (Cat.Hom.toNatIso (F.mapComp m.phi.op.toLoc e.hom.op.toLoc)).app m.eta ≪≫
        (F.map e.hom.op.toLoc).toFunctor.mapIso m.theta ≪≫
        (Cat.Hom.toNatIso (F.mapComp e.inv.op.toLoc e.hom.op.toLoc).symm).app x ≪≫
        eqToIso (congrArg (fun q => (F.map q).toFunctor.obj x) hComp) ≪≫
        (Cat.Hom.toNatIso (F.mapId (LocallyDiscrete.mk (op U)))).app x
  · intro m₀ m₁
    apply Set.ext
    intro p
    let A := U.left.residueField p
    let baseMap : CommRingCat.of ℂ ⟶ A :=
      Spec.preimage (U.left.fromSpecResidueField p ≫ U.hom)
    let : Algebra ℂ A := baseMap.hom.toAlgebra
    let V : Over (Spec (.of ℂ)) :=
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    let j : V ⟶ U :=
      Over.homMk (U.left.fromSpecResidueField p) (Spec.map_preimage _).symm
    let restrictModel (m : Stack.FiniteTypeModelData sY n U x) :
        Stack.FiniteTypeModelData sY n V ((F.map j.op.toLoc).toFunctor.obj x) :=
      { T := m.T
        finiteType := m.finiteType
        eta := m.eta
        phi := j ≫ m.phi
        theta := (Cat.Hom.toNatIso (F.mapComp m.phi.op.toLoc j.op.toLoc)).app m.eta ≪≫
          (F.map j.op.toLoc).toFunctor.mapIso m.theta }
    obtain ⟨T, hT, g₀, g₁, ψ, h₀, h₁, ε, _⟩ :=
      Stack.common_finite_type_refinement ℂ Y sY n A _
        (restrictModel m₀) (restrictModel m₁)
    let : LocallyOfFiniteType T.hom := hT.1
    let : QuasiCompact T.hom := hT.2
    let : LocallyOfFiniteType m₀.T.hom := m₀.finiteType.1
    let : QuasiCompact m₀.T.hom := m₀.finiteType.2
    let : LocallyOfFiniteType m₁.T.hom := m₁.finiteType.1
    let : QuasiCompact m₁.T.hom := m₁.finiteType.2
    have hIso := finiteTypeHomologicalDegreeOpen_eq_of_iso Y sY n T ε γ
    have hPull₀ := (finiteTypeHomologicalDegreeOpen_pullback Y sY n m₀.T T g₀ m₀.eta γ).1
    have hPull₁ := (finiteTypeHomologicalDegreeOpen_pullback Y sY n m₁.T T g₁ m₁.eta γ).1
    have hLoci : g₀.left ⁻¹' (finiteTypeHomologicalDegreeOpen Y sY n m₀.T m₀.eta γ : Set _) =
        g₁.left ⁻¹' (finiteTypeHomologicalDegreeOpen Y sY n m₁.T m₁.eta γ : Set _) :=
      congrArg (fun W : T.left.Opens => (W : Set T.left)) (hPull₀.symm.trans (hIso.trans hPull₁))
    let v : V.left := IsLocalRing.closedPoint A
    have imageOfResiduePoint {T' : Over (Spec (.of ℂ))} {g : T ⟶ T'} {φ : U ⟶ T'}
        (h : ψ ≫ g = j ≫ φ) : g.left (ψ.left v) = φ.left p := by
      change (ψ ≫ g).left v = _
      rw [h]
      exact congrArg φ.left (U.left.fromSpecResidueField_apply p v)
    have hMem := Set.ext_iff.mp hLoci (ψ.left v)
    simp only [Set.mem_preimage] at hMem
    rw [imageOfResiduePoint h₀, imageOfResiduePoint h₁] at hMem
    exact hMem

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.local_lift_of_scheme_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.reflects_iso_of_mono_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.groupoid_scheme_of_affine_scheme_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_rep_backward_theta
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_rep_backward_descent_factor
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.CodimensionGysinRegularImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.IntegralFinite
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Given a surjective morphism `q : P ⟶ V`, a morphism `f : W ⟶ V`, and a point
`w : W` mapping to `yV = f(w)`, there is an algebraically closed field `Ω` with
morphisms `uW : Spec Ω ⟶ W` (hitting `w`) and `γ : Spec Ω ⟶ P` satisfying
`γ ≫ q = uW ≫ f`. -/
private theorem exists_common_field_point_of_surj
    {W P V : Scheme.{u}} (f : W ⟶ V) (q : P ⟶ V) (hq : Surjective q) (w : W) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω)
      (uW : Spec (.of Ω) ⟶ W) (γ : Spec (.of Ω) ⟶ P),
      uW.base (IsLocalRing.closedPoint Ω) = w ∧ γ ≫ q = uW ≫ f := by
  let yV : V.carrier := f.base w
  obtain ⟨yP, hyP⟩ := hq.surj yV
  let φ₁ : V.residueField yV ⟶ W.residueField w :=
    (V.residueFieldCongr rfl).hom ≫ f.residueFieldMap w
  let φ₂ : V.residueField yV ⟶ P.residueField yP :=
    (V.residueFieldCongr hyP.symm).hom ≫ q.residueFieldMap yP
  let kV : Type u := V.residueField yV
  let kW : Type u := W.residueField w
  let kP : Type u := P.residueField yP
  let : Field kV := inferInstanceAs (Field (IsLocalRing.ResidueField (V.presheaf.stalk yV)))
  let : Field kW := inferInstanceAs (Field (IsLocalRing.ResidueField (W.presheaf.stalk w)))
  let : Field kP := inferInstanceAs (Field (IsLocalRing.ResidueField (P.presheaf.stalk yP)))
  let : Algebra kV kW := φ₁.hom.toAlgebra
  let : Algebra kV kP := φ₂.hom.toAlgebra
  have : Nontrivial (kW ⊗[kV] kP) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
      (R := kV) (A := kW) (B := kP) (algebraMap kV kP).injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (kW ⊗[kV] kP)
  have : m.IsMaximal := hm
  let Ω₀ : Type u := (kW ⊗[kV] kP) ⧸ m
  let : Field Ω₀ := Ideal.Quotient.field m
  let Ω : Type u := AlgebraicClosure Ω₀
  let qm := Ideal.Quotient.mk m
  let ψ₁ : W.residueField w ⟶ CommRingCat.of Ω :=
    CommRingCat.ofHom ((algebraMap Ω₀ Ω).comp (qm.comp
      (Algebra.TensorProduct.includeLeftRingHom (R := kV) (A := kW) (B := kP))))
  let ψ₂ : P.residueField yP ⟶ CommRingCat.of Ω :=
    CommRingCat.ofHom ((algebraMap Ω₀ Ω).comp (qm.comp
      (Algebra.TensorProduct.includeRight (R := kV) (A := kW) (B := kP)).toRingHom))
  have hψeq : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂ := by
    ext r
    change algebraMap Ω₀ Ω (qm ((algebraMap kV kW r) ⊗ₜ[kV] (1 : kP))) =
      algebraMap Ω₀ Ω (qm ((1 : kW) ⊗ₜ[kV] (algebraMap kV kP r)))
    congr 2
    calc (algebraMap kV kW r) ⊗ₜ[kV] (1 : kP)
        = (r • (1 : kW)) ⊗ₜ[kV] (1 : kP) := by rw [Algebra.smul_def, mul_one]
      _ = (1 : kW) ⊗ₜ[kV] (r • (1 : kP)) := TensorProduct.smul_tmul r 1 1
      _ = (1 : kW) ⊗ₜ[kV] (algebraMap kV kP r) := by rw [Algebra.smul_def, mul_one]
  refine ⟨Ω, inferInstance, inferInstance,
    Spec.map ψ₁ ≫ W.fromSpecResidueField w,
    Spec.map ψ₂ ≫ P.fromSpecResidueField yP,
    ?_, ?_⟩
  · change W.fromSpecResidueField w ((Spec.map ψ₁).base (IsLocalRing.closedPoint Ω)) = w
    rw [Scheme.fromSpecResidueField_apply]
  · have hres : ∀ {U : Scheme.{u}} {u : U} (h : U ⟶ V) (hu : h.base u = yV)
        (ψ : U.residueField u ⟶ CommRingCat.of Ω),
        (Spec.map ψ ≫ U.fromSpecResidueField u) ≫ h =
          Spec.map (((V.residueFieldCongr hu.symm).hom ≫ h.residueFieldMap u) ≫ ψ) ≫
            V.fromSpecResidueField yV := by
      intro U u h hu ψ
      rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
        Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
      congr 2
      exact (Scheme.residueFieldCongr_fromSpecResidueField hu.symm).symm
    exact (hres q hyP ψ₂).trans ((by rw [← hψeq] : _ = _).trans (hres f rfl ψ₁).symm)

/-- Pointwise action of `ofPresheafHom (yoneda.map f)` on a `T'`-point. -/
private theorem pt_ofPresheafHom_yoneda {X Y T' : Scheme.{u}} (f : X ⟶ Y) (α : T' ⟶ X) :
    pt (yoneda.obj Y)
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).app ⟨op T'⟩).toFunctor.obj
        (ULift.up (Discrete.mk α)))) = α ≫ f :=
  rfl

/-- Descent datum for the invariant-spectrum map out of a chart. -/
private theorem theta_of_groupoid
    (K : Type u) (A : K → Scheme.{u})
    (O : K → StackInGroupoids.{u})
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (i : K) (Rar : Scheme.{u})
    (G : AffineSchemeGroupoid (A i) Rar)
    (Rrep : SpaceRep (a i) (a i)) (eR : yoneda.obj Rar ≅ Rrep.space)
    (hsRe : eR.hom ≫ Rrep.toSource = yoneda.map G.source)
    (htRe : eR.hom ≫ Rrep.toBase = yoneda.map G.target)
    (q0 : A i ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))
    (hInv : ∀ {T' : Scheme.{u}} (r : T' ⟶ Rar), (r ≫ G.source) ≫ q0 = (r ≫ G.target) ≫ q0)
    (ψ : StackInGroupoids.Hom (schemeStack (A i))
      (schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))))
    (hψpt : ∀ {T' : Scheme.{u}} (α : T' ⟶ A i),
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          (((ψ.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk α)))) = α ≫ q0) :
    ∃ θ : ∀ {T' : Scheme.{u}}
        {a₁ b₁ : (schemeStack (A i)).toSchPseudofunctor.obj (.mk (op T'))},
        (((a i).app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((a i).app (.mk (op T'))).toFunctor.obj b₁) →
        (((ψ).app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((ψ).app (.mk (op T'))).toFunctor.obj b₁),
      (∀ {T' T : Scheme.{u}} (φ : T' ⟶ T)
        {a₁ b₁ : (schemeStack (A i)).toSchPseudofunctor.obj (.mk (op T))}
        (e : ((a i).app (.mk (op T))).toFunctor.obj a₁ ≅
          ((a i).app (.mk (op T))).toFunctor.obj b₁),
        ((Cat.Hom.toNatIso (ψ.naturality φ.op.toLoc)).app a₁).hom ≫
          (((schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))).toSchPseudofunctor.map φ.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso ((a i).naturality φ.op.toLoc)).app a₁ ≪≫
          (((O i).toSchPseudofunctor.map φ.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso ((a i).naturality φ.op.toLoc)).app b₁).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality φ.op.toLoc)).app b₁).hom) ∧
      (∀ {T' : Scheme.{u}}
        {a₁ b₁ c₁ : (schemeStack (A i)).toSchPseudofunctor.obj (.mk (op T'))}
        (e₁ : ((a i).app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((a i).app (.mk (op T'))).toFunctor.obj b₁)
        (e₂ : ((a i).app (.mk (op T'))).toFunctor.obj b₁ ≅
          ((a i).app (.mk (op T'))).toFunctor.obj c₁),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) :=
  glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRepBackwardTheta
    K A O a i Rar G Rrep eR hsRe htRe q0 hInv ψ hψpt

/-- Thin kernel-friendly wrapper around `BackwardDescentFactor` with explicit `A'`, `ψ`, `θ`. -/
private theorem apply_descent_factor
    (A' : Scheme.{u}) [IsAffine A'] (O' : StackInGroupoids.{u})
    (a' : StackInGroupoids.Hom (schemeStack A') O')
    (U' : Scheme.{u}) (w' : StackInGroupoids.Hom O' (schemeStack U'))
    (qq' : A' ⟶ U')
    (hqq' : pt (yoneda.obj U')
        ((((a').vcomp (w')).app ⟨op A'⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 A')))) = qq')
    (hwinit' : ∀ (A'' : AlgSpace.{u})
      (h : StackInGroupoids.Hom O' (ofAlgSpace A'')),
      ∃! d : AlgSpace.ofScheme.obj U' ⟶ A'',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (Rar : Scheme.{u}) (G : AffineSchemeGroupoid A' Rar)
    (ψ : StackInGroupoids.Hom (schemeStack A')
      (schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))))
    (hψpt : ∀ {T' : Scheme.{u}} (α : T' ⟶ A'),
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          (((ψ.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk α)))) =
        α ≫ (A'.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))))
    (hlift : ∀ {T' : Scheme.{u}} (x : O'.toSchPseudofunctor.obj (.mk (op T'))),
      ∃ (V' : Scheme.{u}) (e : V' ⟶ T') (s' : V' ⟶ A'),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty (((a').app (.mk (op V'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V' ⟶ A')) from ⟨⟨s'⟩⟩) ≅
          ((O').toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x))
    (θ : ∀ {T' : Scheme.{u}}
        {a₁ b₁ : (schemeStack A').toSchPseudofunctor.obj (.mk (op T'))},
        (((a').app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((a').app (.mk (op T'))).toFunctor.obj b₁) →
        (((ψ).app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((ψ).app (.mk (op T'))).toFunctor.obj b₁))
    (hθnat : ∀ {T' T'' : Scheme.{u}} (φ : T' ⟶ T'')
        {a₁ b₁ : (schemeStack A').toSchPseudofunctor.obj (.mk (op T''))}
        (e : ((a').app (.mk (op T''))).toFunctor.obj a₁ ≅
          ((a').app (.mk (op T''))).toFunctor.obj b₁),
        ((Cat.Hom.toNatIso (ψ.naturality φ.op.toLoc)).app a₁).hom ≫
          (((schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))).toSchPseudofunctor.map φ.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso ((a').naturality φ.op.toLoc)).app a₁ ≪≫
          (((O').toSchPseudofunctor.map φ.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso ((a').naturality φ.op.toLoc)).app b₁).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality φ.op.toLoc)).app b₁).hom)
    (hθcoc : ∀ {T' : Scheme.{u}}
        {a₁ b₁ c₁ : (schemeStack A').toSchPseudofunctor.obj (.mk (op T'))}
        (e₁ : ((a').app (.mk (op T'))).toFunctor.obj a₁ ≅
          ((a').app (.mk (op T'))).toFunctor.obj b₁)
        (e₂ : ((a').app (.mk (op T'))).toFunctor.obj b₁ ≅
          ((a').app (.mk (op T'))).toFunctor.obj c₁),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) :
    ∃ d' : U' ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)),
      ∀ {T' : Scheme.{u}} (α : T' ⟶ A'),
        α ≫ (A'.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
            (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) =
          α ≫ qq' ≫ d' :=
  glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRepBackwardDescentFactor
    A' O' a' U' w' qq' hqq' hwinit' Rar G ψ hψpt hlift θ hθnat hθcoc

/-- Given a finite flat relation groupoid `G` for `a i`, the invariant-spectrum map
factors through `qq i` via a morphism out of the initial coarse scheme `U i`. -/
private theorem descent_factor_of_groupoid
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
    (O : K → StackInGroupoids.{u})
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (i : K)
    (Rar : Scheme.{u}) [IsAffine Rar]
    (G : AffineSchemeGroupoid (A i) Rar)
    (Rrep : SpaceRep (a i) (a i)) (eR : yoneda.obj Rar ≅ Rrep.space)
    (hsRe : eR.hom ≫ Rrep.toSource = yoneda.map G.source)
    (htRe : eR.hom ≫ Rrep.toBase = yoneda.map G.target)
    (hlift_i : ∀ {T' : Scheme.{u}} (x : (O i).toSchPseudofunctor.obj (.mk (op T'))),
      ∃ (V' : Scheme.{u}) (e : V' ⟶ T') (s' : V' ⟶ A i),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty (((a i).app (.mk (op V'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V' ⟶ A i)) from ⟨⟨s'⟩⟩) ≅
          ((O i).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)) :
    ∃ d' : U i ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)),
      ∀ {T' : Scheme.{u}} (α : T' ⟶ A i),
        α ≫ ((A i).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
            (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) =
          α ≫ qq i ≫ d' := by
  have : IsAffine (A i) := hA i
  have hqq_v : pt (yoneda.obj (U i))
      ((((a i).vcomp (w i)).app ⟨op (A i)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (A i))))) = qq i :=
    hqq i
  have hmain : ∀ (q0 : A i ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))
      (hq0 : q0 = (A i).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))))
      (ψ : StackInGroupoids.Hom (schemeStack (A i))
        (schemeStack (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))))
      (hψpt : ∀ {T' : Scheme.{u}} (α : T' ⟶ A i),
        pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
            (((ψ.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk α)))) = α ≫ q0)
      (hInv : ∀ {T' : Scheme.{u}} (r : T' ⟶ Rar), (r ≫ G.source) ≫ q0 = (r ≫ G.target) ≫ q0),
      ∃ d' : U i ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)),
        ∀ {T' : Scheme.{u}} (α : T' ⟶ A i), α ≫ q0 = α ≫ qq i ≫ d' := by
    intro q0 hq0 ψ hψpt hInv
    obtain ⟨θ, hθnat, hθcoc⟩ :=
      theta_of_groupoid K A O a i Rar G Rrep eR hsRe htRe q0 hInv ψ hψpt
    have hψpt' : ∀ {T' : Scheme.{u}} (α : T' ⟶ A i),
        pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
            (((ψ.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk α)))) =
          α ≫ ((A i).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
            (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) := by
      intro T' α
      rw [hψpt α, hq0]
    obtain ⟨d', hd'⟩ :=
      apply_descent_factor (A i) (O i) (a i) (U i) (w i) (qq i) hqq_v (hwinit i)
        Rar G ψ hψpt' hlift_i θ hθnat hθcoc
    refine ⟨d', fun {T'} α => ?_⟩
    rw [hq0]
    exact hd' α
  exact hmain
    ((A i).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))))
    rfl
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map
      ((A i).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))))))
    (fun α => pt_ofPresheafHom_yoneda _ α)
    (fun r => by
      rw [Category.assoc, Category.assoc, Scheme.isoSpec_hom,
        ← Scheme.Hom.affineCoequalizerπ_def G.source G.target,
        Scheme.Hom.affineCoequalizer_condition G.source G.target])

/-- Given a finite flat relation groupoid `G` for the self 2-fibre product of `a i`,
two geometric points of `A i` with the same `qq i`-image have isomorphic images in `O i`. -/
private theorem relation_iso_of_groupoid
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
    (O : K → StackInGroupoids.{u})
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (i : K)
    (Rar : Scheme.{u}) [IsAffine Rar]
    (G : AffineSchemeGroupoid (A i) Rar)
    (Rrep : SpaceRep (a i) (a i)) (eR : yoneda.obj Rar ≅ Rrep.space)
    (hsRe : eR.hom ≫ Rrep.toSource = yoneda.map G.source)
    (htRe : eR.hom ≫ Rrep.toBase = yoneda.map G.target)
    (hsFin : IsFinite G.source) (hsFlat : Flat G.source)
    (hsLfp : LocallyOfFinitePresentation G.source)
    (htFin : IsFinite G.target) (htFlat : Flat G.target)
    (htLfp : LocallyOfFinitePresentation G.target)
    (hlift_i : ∀ {T' : Scheme.{u}} (x : (O i).toSchPseudofunctor.obj (.mk (op T'))),
      ∃ (V' : Scheme.{u}) (e : V' ⟶ T') (s' : V' ⟶ A i),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty (((a i).app (.mk (op V'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V' ⟶ A i)) from ⟨⟨s'⟩⟩) ≅
          ((O i).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)) :
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (u₀ u₁ : Spec (.of Ω) ⟶ A i),
      u₀ ≫ qq i = u₁ ≫ qq i →
      Nonempty (((a i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk u₁)) ≅
        ((a i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk u₀))) := by
  have : IsAffine (A i) := hA i
  let q0 : A i ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)) :=
    (A i).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))
  obtain ⟨_, _, _, _, _, _, _, _, hTag03BL⟩ :=
    groupoidSchemeOfAffineSchemeGroupoid (A i) Rar G
      hsFin hsFlat hsLfp htFin htFlat htLfp
  obtain ⟨d', hd'⟩ :=
    descent_factor_of_groupoid K A hA O a U w hwinit qq hqq i Rar G Rrep eR hsRe htRe hlift_i
  intro Ω _ _ u₀ u₁ hqq_eq
  have hq0_eq : u₀ ≫ q0 = u₁ ≫ q0 := by
    rw [hd' u₀, hd' u₁, ← Category.assoc, ← Category.assoc, hqq_eq]
  obtain ⟨r, hr_t, hr_s⟩ := hTag03BL Ω u₀ u₁ hq0_eq
  let xr := Rrep.objOf (eR.hom.app (op (Spec (.of Ω))) r)
  have hxr_fst : xr.fst = ULift.up (Discrete.mk u₁) := by
    apply ULift.ext; apply CategoryTheory.Discrete.ext
    show pt (yoneda.obj (A i)) xr.fst = u₁
    calc pt (yoneda.obj (A i)) xr.fst
        = (eR.hom ≫ Rrep.toSource).app (op (Spec (.of Ω))) r := (Rrep.toSource_app _ _).symm
      _ = (yoneda.map G.source).app (op (Spec (.of Ω))) r := by rw [hsRe]
      _ = r ≫ G.source := by simp
      _ = u₁ := hr_s
  have hxr_snd : xr.snd = ULift.up (Discrete.mk u₀) := by
    apply ULift.ext; apply CategoryTheory.Discrete.ext
    show pt (yoneda.obj (A i)) xr.snd = u₀
    calc pt (yoneda.obj (A i)) xr.snd
        = (eR.hom ≫ Rrep.toBase).app (op (Spec (.of Ω))) r := (Rrep.toBase_app _ _).symm
      _ = (yoneda.map G.target).app (op (Spec (.of Ω))) r := by rw [htRe]
      _ = r ≫ G.target := by simp
      _ = u₀ := hr_t
  refine ⟨?_⟩
  rw [← hxr_fst, ← hxr_snd]
  exact xr.iso

/-- Two geometric points of the affine chart of a finite flat presentation whose
images in the initial coarse scheme agree have isomorphic images in the stack. -/
private theorem relation_iso_of_coarse_eq
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
    (O : K → StackInGroupoids.{u})
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (i : K)
    (hlift_i : ∀ {T' : Scheme.{u}} (x : (O i).toSchPseudofunctor.obj (.mk (op T'))),
      ∃ (V' : Scheme.{u}) (e : V' ⟶ T') (s' : V' ⟶ A i),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty (((a i).app (.mk (op V'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V' ⟶ A i)) from ⟨⟨s'⟩⟩) ≅
          ((O i).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)) :
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (u₀ u₁ : Spec (.of Ω) ⟶ A i),
      u₀ ≫ qq i = u₁ ≫ qq i →
      Nonempty (((a i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk u₁)) ≅
        ((a i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk u₀))) := by
  obtain ⟨Rrep, Rar, eR, pR, hpRe, hpRfin, hpRflat, hpRlfp, _hpRsurj⟩ :=
    hfin i (A i) (a i)
  have : IsAffine Rar :=
    Stacks.AlgebraicGeometry.Space.isAffine_of_isFinite pR hpRfin (hA i)
  let sR : Rar ⟶ A i := (eR.hom ≫ Rrep.toSource).app (op Rar) (𝟙 Rar)
  have hsRe : eR.hom ≫ Rrep.toSource = yoneda.map sR := by
    ext T' x
    have hnat := (eR.hom ≫ Rrep.toSource).naturality x.op
    have happ := congrArg (fun g => g (𝟙 Rar)) hnat
    simpa [sR] using happ
  obtain ⟨G, hGs, hGt, hGinv_invol, -⟩ :=
    wellNighAffine_groupoid_laws (O i) (A i) (a i) Rrep Rar eR sR pR hsRe hpRe
  have : IsIso G.inverse := ⟨⟨G.inverse, hGinv_invol, hGinv_invol⟩⟩
  have hsG : G.source = G.inverse ≫ pR := by
    rw [← hGt, G.inverse_target]
  have htFin : IsFinite G.target := hGt.symm ▸ hpRfin
  have htFlat : Flat G.target := hGt.symm ▸ hpRflat
  have htLfp : LocallyOfFinitePresentation G.target := hGt.symm ▸ hpRlfp
  have hsFin : IsFinite G.source := by rw [hsG]; have := hpRfin; infer_instance
  have hsFlat : Flat G.source := by rw [hsG]; have := hpRflat; infer_instance
  have hsLfp : LocallyOfFinitePresentation G.source := by rw [hsG]; have := hpRlfp; infer_instance
  exact relation_iso_of_groupoid K A hA O a U w hwinit qq hqq i Rar G Rrep eR
    (hGs.symm ▸ hsRe) (hGt.symm ▸ hpRe) hsFin hsFlat hsLfp htFin htFlat htLfp hlift_i

/-- The representing step for the pairwise overlap coarse scheme: given the atlas
and the open overlap schemes `V i j` with their epi covers `q i j`, a scheme `T` maps
to `V i j` over `U i` and `U j` exactly when the given object of `O i` over `T` and
morphism to `U j` come from a common object of the double chart. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_rep_backward"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRepBackward
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (hsrep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k)) (ι : ∀ k, A k ⟶ S)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hιcov : ∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x)
    (hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂))
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (hopen : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : K → K → Scheme.{u}) (πi : ∀ i j, P i j ⟶ A i) (πj : ∀ i j, P i j ⟶ A j)
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (hfac : ∀ i j, πi i j ≫ ι i = πj i j ≫ ι j)
    (huniv : ∀ i j (T : Scheme.{u}) (ti : T ⟶ A i) (tj : T ⟶ A j),
      ti ≫ ι i = tj ≫ ι j →
      ∃! u : T ⟶ P i j, u ≫ πi i j = ti ∧ u ≫ πj i j = tj)
    (hatlas : ∀ i j, ∃ (zi : (O i).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (zj : (O j).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (_e : ((o i).app ⟨op (P i j)⟩).toFunctor.obj zi ≅
        ((o j).app ⟨op (P i j)⟩).toFunctor.obj zj),
      pt (yoneda.obj (U i)) (((w i).app ⟨op (P i j)⟩).toFunctor.obj zi) =
        πi i j ≫ qq i ∧
      pt (yoneda.obj (U j)) (((w j).app ⟨op (P i j)⟩).toFunctor.obj zj) =
        πj i j ≫ qq j ∧
      zi = ((a i).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πi i j))) ∧
      zj = ((a j).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πj i j))))
    (V : K → K → Scheme.{u})
    (f : ∀ i j, V i j ⟶ U i) (g : ∀ i j, V i j ⟶ U j)
    (q : ∀ i j, P i j ⟶ V i j)
    (hVopen : ∀ i j, IsOpenImmersion (f i j) ∧ IsOpenImmersion (g i j))
    (hq : ∀ i j, Surjective (q i j) ∧
      (∀ x, Function.Injective ((q i j).stalkMap x)) ∧
      q i j ≫ f i j = πi i j ≫ qq i ∧ q i j ≫ g i j = πj i j ≫ qq j) :
    ∀ (i j : K) (T : Scheme.{u}) (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
        (uⱼ : T ⟶ U j),
        (∃ v : T ⟶ V i j,
          v ≫ f i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          v ≫ g i j = uⱼ) →
        ∃ (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ := by
  classical
  -- Helper: pulling back an object along `φ : T' ⟶ T` composes its `w k`-point with `φ`.
  have hpt_pull : ∀ {k : K} (T₁ T₂ : Scheme.{u}) (φ : T₂ ⟶ T₁)
      (z : (O k).toSchPseudofunctor.obj ⟨op T₁⟩),
      pt (yoneda.obj (U k))
          (((w k).app ⟨op T₂⟩).toFunctor.obj
            (((O k).toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj z)) =
        φ ≫ pt (yoneda.obj (U k)) (((w k).app ⟨op T₁⟩).toFunctor.obj z) := by
    intro k T₁ T₂ φ z
    have hNat := (Cat.Hom.toNatIso ((w k).naturality φ.op.toLoc)).app z
    exact hom_eq (yoneda.obj (U k)) hNat.hom
  -- Helper: the `w k`-point of an atlas object `a k (t')` is `t' ≫ qq k`.
  have hpt_a : ∀ (k : K) (T' : Scheme.{u}) (t' : T' ⟶ A k),
      pt (yoneda.obj (U k))
          (((w k).app ⟨op T'⟩).toFunctor.obj
            (((a k).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk t')))) =
        t' ≫ qq k := by
    intro k T' t'
    let eta := (a k).vcomp (w k)
    let phi : T' ⟶ U k := t' ≫ qq k
    have hNat : ((eta.app ⟨op T'⟩).toFunctor.obj
          (((schemeStack (A k)).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k)))))) ≅
        (((schemeStack (U k)).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A k)⟩).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k)))))) :=
      (Cat.Hom.toNatIso (eta.naturality t'.op.toLoc)).app _
    have hF : ((schemeStack (A k)).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
            ULift.up (Discrete.mk (𝟙 (A k)))) =
        (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op T'⟩ from
          ULift.up (Discrete.mk t')) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (A k)).map (Opposite.op t') (𝟙 (A k)) = t'
      simp
    have hG : ((schemeStack (U k)).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A k)⟩).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k))))) =
        (show (schemeStack (U k)).toSchPseudofunctor.obj ⟨op T'⟩ from
          ULift.up (Discrete.mk phi)) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (U k)).map (Opposite.op t')
          (pt (yoneda.obj (U k))
            ((eta.app ⟨op (A k)⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 (A k)))))) = t' ≫ qq k
      rw [← hqq k]
      rfl
    rw [hF, hG] at hNat
    exact hom_eq (yoneda.obj (U k)) hNat.hom
  -- Helper: `o k` reflects isomorphisms (since it is representable by open immersions, hence monos).
  have ho_reflects_iso : ∀ (k : K) (W : Scheme.{u})
      (x y : (O k).toSchPseudofunctor.obj ⟨op W⟩),
      Nonempty (((o k).app ⟨op W⟩).toFunctor.obj x ≅ ((o k).app ⟨op W⟩).toFunctor.obj y) →
      Nonempty (x ≅ y) :=
    fun k W x y h => reflectsIso_of_mono_rep (o k) (fun t => by
      obtain ⟨R, Z, e, p, hp, hpopen⟩ := hopen k W t
      haveI : IsOpenImmersion p := hpopen
      haveI : ∀ S, Mono ((yoneda.map p).app S) := fun _ =>
        (mono_iff_injective _).2 fun _ _ h => (cancel_mono p).1 h
      haveI : Mono (yoneda.map p) := NatTrans.mono_of_mono_app _
      refine ⟨R, ?_⟩
      rw [(Iso.eq_inv_comp e).2 hp]
      exact mono_comp _ _) x y h
  -- Helper: from `hfin k` we get a finite flat lfp surjective cover lifting any object of `O k`.
  have hlift_k : ∀ (k : K) {T' : Scheme.{u}} (x : (O k).toSchPseudofunctor.obj (.mk (op T'))),
      ∃ (V' : Scheme.{u}) (e : V' ⟶ T') (s' : V' ⟶ A k),
        IsFinite e ∧ Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty (((a k).app (.mk (op V'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V' ⟶ A k)) from ⟨⟨s'⟩⟩) ≅
          ((O k).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) := fun k {T'} x => by
    obtain ⟨V', p, s', ⟨h1, h2, h3, h4⟩, hiso⟩ :=
      exists_local_lift_of_scheme_rep (a k)
        (Q := fun _ _ p => IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (hfin k T') x
    exact ⟨V', p, s', h1, h2, h3, h4, hiso⟩
  intro i j T zᵢ uⱼ ⟨v, hvf, hvg⟩
  have : IsAffine (A i) := hA i
  have : IsOpenImmersion (f i j) := (hVopen i j).1
  have : IsOpenImmersion (g i j) := (hVopen i j).2
  -- Step 1: Two geometric points of `A i` with the same `qq i`-image have isomorphic images in `O i`.
  have hrel_iso : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (u₀ u₁ : Spec (.of Ω) ⟶ A i),
      u₀ ≫ qq i = u₁ ≫ qq i →
      Nonempty (((a i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk u₁)) ≅
        ((a i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk u₀))) :=
    relation_iso_of_coarse_eq K A hA O a hfin U w hwinit qq hqq i (fun x => by
      obtain ⟨V', e, s', _, hflat, hlfp, hsurj, hiso⟩ := hlift_k i x
      exact ⟨V', e, s', hflat, hlfp, hsurj, hiso⟩)
  -- Step 2: Represent `o j ×_{FP} o i(zᵢ)` by an open immersion `pZ : Z ⟶ T`.
  let tiTrans : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'') :=
    pointTrans (twoFibreProductStack f' f'').toSchPseudofunctor T
      (((o i).app ⟨op T⟩).toFunctor.obj zᵢ)
  obtain ⟨RZ, Z, eZ, pZ, hpZe, hpZopen⟩ := hopen j T tiTrans
  have := hpZopen
  let xZ : RZ.space.obj (op Z) := eZ.hom.app (op Z) (𝟙 Z)
  let cZ := RZ.objOf xZ
  let zⱼZ : (O j).toSchPseudofunctor.obj ⟨op Z⟩ := cZ.fst
  have hcZ_snd_pt : pt (yoneda.obj T) cZ.snd = pZ := by
    have happ : RZ.toBase.app (op Z) xZ = pZ := by
      show RZ.toBase.app (op Z) (eZ.hom.app (op Z) (𝟙 Z)) = pZ
      have hp' : pZ = (yoneda.map pZ).app (op Z) (𝟙 Z) := by simp
      rw [hp', ← hpZe]; simp
    rw [RZ.toBase_app] at happ
    exact happ
  have hcZ_snd : cZ.snd = ULift.up (Discrete.mk pZ) := by
    apply ULift.ext; apply CategoryTheory.Discrete.ext; exact hcZ_snd_pt
  let zᵢZ : (O i).toSchPseudofunctor.obj ⟨op Z⟩ :=
    ((O i).toSchPseudofunctor.map pZ.op.toLoc).toFunctor.obj zᵢ
  have htiZ : (tiTrans.app ⟨op Z⟩).toFunctor.obj cZ.snd =
      ((twoFibreProductStack f' f'').toSchPseudofunctor.map pZ.op.toLoc).toFunctor.obj
        (((o i).app ⟨op T⟩).toFunctor.obj zᵢ) := by
    rw [hcZ_snd]; rfl
  let e₀ : ((o i).app ⟨op Z⟩).toFunctor.obj zᵢZ ≅
      ((o j).app ⟨op Z⟩).toFunctor.obj zⱼZ :=
    ((Cat.Hom.toNatIso ((o i).naturality pZ.op.toLoc)).app zᵢ) ≪≫
      eqToIso htiZ.symm ≪≫ cZ.iso.symm
  -- Step 3: Prove `pZ` is surjective (hence an isomorphism) using geometric points.
  have hpZ_surj : Function.Surjective pZ.base := by
    intro x
    let ξ₀ : Spec (T.residueField x) ⟶ T := T.fromSpecResidueField x
    let zᵢx : (O i).toSchPseudofunctor.obj ⟨op (Spec (T.residueField x))⟩ :=
      ((O i).toSchPseudofunctor.map ξ₀.op.toLoc).toFunctor.obj zᵢ
    obtain ⟨Wk, pk, α₀, _hpkfin, _hpkflat, _hpklfp, hpksurj, ⟨eα₀⟩⟩ := hlift_k i zᵢx
    have := hpksurj
    let x₀ : Spec (T.residueField x) := IsLocalRing.closedPoint (T.residueField x)
    obtain ⟨wk, hwk⟩ := hpksurj.surj x₀
    obtain ⟨Ω, hFieldΩ, hAlgClosedΩ, uW, γ, huW_wk, hγq_raw⟩ :=
      exists_common_field_point_of_surj (pk ≫ ξ₀ ≫ v) (q i j) (hq i j).1 wk
    let : Field Ω := hFieldΩ
    let : IsAlgClosed Ω := hAlgClosedΩ
    let ξΩ : Spec (.of Ω) ⟶ T := uW ≫ pk ≫ ξ₀
    let α : Spec (.of Ω) ⟶ A i := uW ≫ α₀
    -- `γ ≫ q i j = ξΩ ≫ v`.
    have hγq : γ ≫ q i j = ξΩ ≫ v := by
      simpa only [ξΩ, Category.assoc] using hγq_raw
    -- Lift `zᵢ` over `ξΩ` to `α`.
    have hα_iso : ((a i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk α)) ≅
        ((O i).toSchPseudofunctor.map ξΩ.op.toLoc).toFunctor.obj zᵢ := by
      have hnat_a := (Cat.Hom.toNatIso ((a i).naturality uW.op.toLoc)).app
        (ULift.up (Discrete.mk α₀))
      have hF : ((schemeStack (A i)).toSchPseudofunctor.map uW.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk α₀)) =
          (ULift.up (Discrete.mk α) : (schemeStack (A i)).toSchPseudofunctor.obj ⟨op (Spec (.of Ω))⟩) := by
        apply ULift.ext; apply CategoryTheory.Discrete.ext
        show (yoneda.obj (A i)).map uW.op α₀ = uW ≫ α₀
        simp
      have hpull_eα := ((O i).toSchPseudofunctor.map uW.op.toLoc).toFunctor.mapIso eα₀
      have hcomp_1 := (Cat.Hom.toNatIso
        ((O i).toSchPseudofunctor.mapComp pk.op.toLoc uW.op.toLoc)).app zᵢx
      have hcomp_2 := (Cat.Hom.toNatIso
        ((O i).toSchPseudofunctor.mapComp ξ₀.op.toLoc (uW ≫ pk).op.toLoc)).app zᵢ
      rw [← hF]
      exact hnat_a ≪≫ hpull_eα ≪≫ hcomp_1.symm ≪≫ hcomp_2.symm
    -- Show `α ≫ qq i = (γ ≫ πi i j) ≫ qq i`.
    have hqq_eq : α ≫ qq i = (γ ≫ πi i j) ≫ qq i := by
      calc α ≫ qq i
          = pt (yoneda.obj (U i))
              (((w i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
                (((a i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk α)))) :=
            (hpt_a i (Spec (.of Ω)) α).symm
        _ = pt (yoneda.obj (U i))
              (((w i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
                (((O i).toSchPseudofunctor.map ξΩ.op.toLoc).toFunctor.obj zᵢ)) :=
            hom_eq (yoneda.obj (U i)) (((w i).app ⟨op (Spec (.of Ω))⟩).toFunctor.mapIso hα_iso).hom
        _ = ξΩ ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) :=
            hpt_pull T (Spec (.of Ω)) ξΩ zᵢ
        _ = ξΩ ≫ v ≫ f i j := by rw [← hvf]
        _ = (γ ≫ q i j) ≫ f i j := by rw [← Category.assoc, ← hγq]
        _ = γ ≫ πi i j ≫ qq i := by rw [Category.assoc, (hq i j).2.2.1]
        _ = (γ ≫ πi i j) ≫ qq i := by rw [← Category.assoc]
    -- Get an isomorphism in `O i` between the images of `γ ≫ πi i j` and `α`.
    obtain ⟨e_rel⟩ := hrel_iso Ω α (γ ≫ πi i j) hqq_eq
    -- Combine with `hatlas i j` pulled back along `γ`.
    obtain ⟨ziP, zjP, eP, _, _, hziP, hzjP⟩ := hatlas i j
    let zⱼΩ : (O j).toSchPseudofunctor.obj ⟨op (Spec (.of Ω))⟩ :=
      ((O j).toSchPseudofunctor.map γ.op.toLoc).toFunctor.obj zjP
    have hnat_ai_γ := (Cat.Hom.toNatIso ((a i).naturality γ.op.toLoc)).app
      (ULift.up (Discrete.mk (πi i j)))
    have hF_γ : ((schemeStack (A i)).toSchPseudofunctor.map γ.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (πi i j))) =
        (ULift.up (Discrete.mk (γ ≫ πi i j)) :
          (schemeStack (A i)).toSchPseudofunctor.obj ⟨op (Spec (.of Ω))⟩) := by
      apply ULift.ext; apply CategoryTheory.Discrete.ext
      show (yoneda.obj (A i)).map γ.op (πi i j) = γ ≫ πi i j
      simp
    let e_γ_zi : ((O i).toSchPseudofunctor.map γ.op.toLoc).toFunctor.obj ziP ≅
        ((a i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk (γ ≫ πi i j))) := by
      rw [hziP, ← hF_γ]
      exact hnat_ai_γ.symm
    let e_P_γ : ((o i).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
          (((O i).toSchPseudofunctor.map γ.op.toLoc).toFunctor.obj ziP) ≅
        ((o j).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj zⱼΩ :=
      ((Cat.Hom.toNatIso ((o i).naturality γ.op.toLoc)).app ziP) ≪≫
        ((twoFibreProductStack f' f'').toSchPseudofunctor.map γ.op.toLoc).toFunctor.mapIso eP ≪≫
        ((Cat.Hom.toNatIso ((o j).naturality γ.op.toLoc)).app zjP).symm
    let e_final_Ω : ((o j).app ⟨op (Spec (.of Ω))⟩).toFunctor.obj zⱼΩ ≅
        (tiTrans.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj (ULift.up (Discrete.mk ξΩ)) :=
      e_P_γ.symm ≪≫
        ((o i).app ⟨op (Spec (.of Ω))⟩).toFunctor.mapIso (e_γ_zi ≪≫ e_rel ≪≫ hα_iso) ≪≫
        ((Cat.Hom.toNatIso ((o i).naturality ξΩ.op.toLoc)).app zᵢ)
    let cΩ : CategoricalPullback ((o j).app ⟨op (Spec (.of Ω))⟩).toFunctor
        (tiTrans.app ⟨op (Spec (.of Ω))⟩).toFunctor :=
      ⟨zⱼΩ, ULift.up (Discrete.mk ξΩ), e_final_Ω⟩
    let ξZ : Spec (.of Ω) ⟶ Z := eZ.inv.app (op (Spec (.of Ω))) (RZ.pointOf cΩ)
    have hξZ_pZ : ξZ ≫ pZ = ξΩ := by
      have hinvapp : ∀ z : RZ.space.obj (op (Spec (.of Ω))),
          eZ.hom.app (op (Spec (.of Ω))) (eZ.inv.app (op (Spec (.of Ω))) z) = z := by
        intro z
        have h : ((eZ.inv ≫ eZ.hom).app (op (Spec (.of Ω)))) z = z := by
          rw [eZ.inv_hom_id]; rfl
        exact h
      have h1 : (yoneda.map pZ).app (op (Spec (.of Ω))) ξZ =
          RZ.toBase.app (op (Spec (.of Ω))) (RZ.pointOf cΩ) := by
        calc (yoneda.map pZ).app (op (Spec (.of Ω))) ξZ
            = (eZ.hom ≫ RZ.toBase).app (op (Spec (.of Ω))) ξZ := by rw [hpZe]
          _ = RZ.toBase.app (op (Spec (.of Ω))) (eZ.hom.app (op (Spec (.of Ω))) ξZ) := rfl
          _ = RZ.toBase.app (op (Spec (.of Ω))) (RZ.pointOf cΩ) := by rw [hinvapp]
      have h2 : (yoneda.map pZ).app (op (Spec (.of Ω))) ξZ = ξZ ≫ pZ := by simp
      rw [h2, RZ.toBase_app] at h1
      obtain ⟨e⟩ := RZ.pointOf_eq_iff.mp (RZ.pointOf_objOf (RZ.pointOf cΩ))
      rw [h1]
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd
    refine ⟨ξZ.base (IsLocalRing.closedPoint Ω), ?_⟩
    calc pZ.base (ξZ.base (IsLocalRing.closedPoint Ω))
        = ξΩ.base (IsLocalRing.closedPoint Ω) := by
          rw [← hξZ_pZ]; rfl
      _ = x := by
          change ξ₀.base (pk.base (uW.base (IsLocalRing.closedPoint Ω))) = x
          rw [huW_wk, hwk, Scheme.fromSpecResidueField_apply]
  have : IsIso pZ :=
    Stacks.Chow.isIso_of_isOpenImmersion_of_surjective pZ hpZ_surj
  -- Step 4: Transport `zⱼZ` along `inv pZ` to get `zⱼ` over `T` and `e : o i zᵢ ≅ o j zⱼ`.
  let zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩ :=
    ((O j).toSchPseudofunctor.map (inv pZ).op.toLoc).toFunctor.obj zⱼZ
  have hzⱼ_pull : ((O j).toSchPseudofunctor.map pZ.op.toLoc).toFunctor.obj zⱼ ≅ zⱼZ := by
    have h1 := (Cat.Hom.toNatIso
      ((O j).toSchPseudofunctor.mapComp (inv pZ).op.toLoc pZ.op.toLoc)).app zⱼZ
    have hcomp_Z : (inv pZ).op.toLoc ≫ pZ.op.toLoc = (𝟙 (op Z)).toLoc := by
      change (pZ ≫ inv pZ).op.toLoc = (𝟙 Z).op.toLoc
      rw [IsIso.hom_inv_id]
    have h2 : ((O j).toSchPseudofunctor.map ((inv pZ).op.toLoc ≫ pZ.op.toLoc)).toFunctor.obj zⱼZ ≅
        ((O j).toSchPseudofunctor.map (𝟙 (op Z)).toLoc).toFunctor.obj zⱼZ :=
      eqToIso (by rw [hcomp_Z])
    exact h1.symm ≪≫ h2 ≪≫
      (Cat.Hom.toNatIso ((O j).toSchPseudofunctor.mapId ⟨op Z⟩)).app zⱼZ
  have hcomp_id_T : pZ.op.toLoc ≫ (inv pZ).op.toLoc = 𝟙 (LocallyDiscrete.mk (op T)) := by
    change (inv pZ ≫ pZ).op.toLoc = (𝟙 T).op.toLoc
    rw [IsIso.inv_hom_id]
  let e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅ ((o j).app ⟨op T⟩).toFunctor.obj zⱼ :=
    ((Cat.Hom.toNatIso ((twoFibreProductStack f' f'').toSchPseudofunctor.mapId ⟨op T⟩)).app _).symm ≪≫
      eqToIso (by rw [← hcomp_id_T]) ≪≫
      (Cat.Hom.toNatIso
        ((twoFibreProductStack f' f'').toSchPseudofunctor.mapComp pZ.op.toLoc (inv pZ).op.toLoc)).app _ ≪≫
      ((twoFibreProductStack f' f'').toSchPseudofunctor.map (inv pZ).op.toLoc).toFunctor.mapIso
        (((Cat.Hom.toNatIso ((o i).naturality pZ.op.toLoc)).app zᵢ).symm ≪≫ e₀) ≪≫
      ((Cat.Hom.toNatIso ((o j).naturality (inv pZ).op.toLoc)).app zⱼZ).symm
  -- Step 5: Verify `pt (w j zⱼ) = uⱼ` by pulling back to an fppf cover of `Z`.
  refine ⟨zⱼ, e, ?_⟩
  apply (cancel_epi pZ).mp
  rw [← hpt_pull T Z pZ zⱼ]
  have hpt_zⱼZ : pt (yoneda.obj (U j))
        (((w j).app ⟨op Z⟩).toFunctor.obj
          (((O j).toSchPseudofunctor.map pZ.op.toLoc).toFunctor.obj zⱼ)) =
      pt (yoneda.obj (U j)) (((w j).app ⟨op Z⟩).toFunctor.obj zⱼZ) :=
    hom_eq (yoneda.obj (U j)) (((w j).app ⟨op Z⟩).toFunctor.mapIso hzⱼ_pull).hom
  rw [hpt_zⱼZ, ← hvg, ← Category.assoc]
  -- Lift `zⱼZ` over `p₁ : W₁ ⟶ Z`, then lift `zᵢZ` over `p₂ : W₂ ⟶ W₁`.
  obtain ⟨W₁, p₁, β₁, _, hp₁flat, hp₁lfp, hp₁surj, ⟨eβ₁⟩⟩ := hlift_k j zⱼZ
  have := hp₁flat; have := hp₁lfp; have := hp₁surj
  have : EffectiveEpi p₁ := inferInstance
  let zᵢW₁ : (O i).toSchPseudofunctor.obj ⟨op W₁⟩ :=
    ((O i).toSchPseudofunctor.map p₁.op.toLoc).toFunctor.obj zᵢZ
  obtain ⟨W₂, p₂, α₂, _, hp₂flat, hp₂lfp, hp₂surj, ⟨eα₂⟩⟩ := hlift_k i zᵢW₁
  have := hp₂flat; have := hp₂lfp; have := hp₂surj
  have : EffectiveEpi p₂ := inferInstance
  apply (cancel_epi p₁).mp
  apply (cancel_epi p₂).mp
  let π : W₂ ⟶ Z := p₂ ≫ p₁
  let ρ : W₂ ⟶ T := π ≫ pZ
  let β₂ : W₂ ⟶ A j := p₂ ≫ β₁
  -- Rewrite LHS as `pt (w j (a j β₂))` and RHS as `ρ ≫ v ≫ g i j`.
  have hL : p₂ ≫ p₁ ≫ pt (yoneda.obj (U j)) (((w j).app ⟨op Z⟩).toFunctor.obj zⱼZ) =
      pt (yoneda.obj (U j))
        (((w j).app ⟨op W₂⟩).toFunctor.obj
          (((a j).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk β₂)))) := by
    have hnat_aj := (Cat.Hom.toNatIso ((a j).naturality p₂.op.toLoc)).app
      (ULift.up (Discrete.mk β₁))
    have hF : ((schemeStack (A j)).toSchPseudofunctor.map p₂.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk β₁)) =
        (ULift.up (Discrete.mk β₂) : (schemeStack (A j)).toSchPseudofunctor.obj ⟨op W₂⟩) := by
      apply ULift.ext; apply CategoryTheory.Discrete.ext
      show (yoneda.obj (A j)).map p₂.op β₁ = p₂ ≫ β₁; simp
    have hβ₂_iso : ((a j).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk β₂)) ≅
        ((O j).toSchPseudofunctor.map π.op.toLoc).toFunctor.obj zⱼZ := by
      rw [← hF]
      exact hnat_aj ≪≫ ((O j).toSchPseudofunctor.map p₂.op.toLoc).toFunctor.mapIso eβ₁ ≪≫
        ((Cat.Hom.toNatIso
          ((O j).toSchPseudofunctor.mapComp p₁.op.toLoc p₂.op.toLoc)).app zⱼZ).symm
    rw [hom_eq (yoneda.obj (U j)) (((w j).app ⟨op W₂⟩).toFunctor.mapIso hβ₂_iso).hom,
      hpt_pull Z W₂ π zⱼZ, Category.assoc]
  have hα₂_iso : ((a i).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk α₂)) ≅
      ((O i).toSchPseudofunctor.map ρ.op.toLoc).toFunctor.obj zᵢ :=
    eα₂ ≪≫
      ((Cat.Hom.toNatIso
        ((O i).toSchPseudofunctor.mapComp p₁.op.toLoc p₂.op.toLoc)).app zᵢZ).symm ≪≫
      ((Cat.Hom.toNatIso
        ((O i).toSchPseudofunctor.mapComp pZ.op.toLoc π.op.toLoc)).app zᵢ).symm
  have hβ₂_iso : ((a j).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk β₂)) ≅
      ((O j).toSchPseudofunctor.map π.op.toLoc).toFunctor.obj zⱼZ := by
    have hnat_aj := (Cat.Hom.toNatIso ((a j).naturality p₂.op.toLoc)).app
      (ULift.up (Discrete.mk β₁))
    have hF : ((schemeStack (A j)).toSchPseudofunctor.map p₂.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk β₁)) =
        (ULift.up (Discrete.mk β₂) : (schemeStack (A j)).toSchPseudofunctor.obj ⟨op W₂⟩) := by
      apply ULift.ext; apply CategoryTheory.Discrete.ext
      show (yoneda.obj (A j)).map p₂.op β₁ = p₂ ≫ β₁; simp
    rw [← hF]
    exact hnat_aj ≪≫ ((O j).toSchPseudofunctor.map p₂.op.toLoc).toFunctor.mapIso eβ₁ ≪≫
      ((Cat.Hom.toNatIso
        ((O j).toSchPseudofunctor.mapComp p₁.op.toLoc p₂.op.toLoc)).app zⱼZ).symm
  have h_o_eq : ((o i).app ⟨op W₂⟩).toFunctor.obj
        (((a i).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk α₂))) ≅
      ((o j).app ⟨op W₂⟩).toFunctor.obj
        (((a j).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk β₂))) :=
    ((o i).app ⟨op W₂⟩).toFunctor.mapIso eα₂ ≪≫
      ((Cat.Hom.toNatIso ((o i).naturality p₂.op.toLoc)).app zᵢW₁) ≪≫
      ((twoFibreProductStack f' f'').toSchPseudofunctor.map p₂.op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso ((o i).naturality p₁.op.toLoc)).app zᵢZ ≪≫
          ((twoFibreProductStack f' f'').toSchPseudofunctor.map p₁.op.toLoc).toFunctor.mapIso e₀ ≪≫
          ((Cat.Hom.toNatIso ((o j).naturality p₁.op.toLoc)).app zⱼZ).symm) ≪≫
      ((Cat.Hom.toNatIso ((o j).naturality p₂.op.toLoc)).app _).symm ≪≫
      ((o j).app ⟨op W₂⟩).toFunctor.mapIso
        (((O j).toSchPseudofunctor.map p₂.op.toLoc).toFunctor.mapIso eβ₁.symm ≪≫
          ((Cat.Hom.toNatIso ((a j).naturality p₂.op.toLoc)).app
            (ULift.up (Discrete.mk β₁))).symm)
  obtain ⟨celli, -⟩ := (hcart i).exists_lift_isEquivalence
  obtain ⟨cellj, -⟩ := (hcart j).exists_lift_isEquivalence
  let isoi : ∀ (t : W₂ ⟶ A i),
      ((o i).app ⟨op W₂⟩).toFunctor.obj
          (((a i).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk t))) ≅
        s.app ⟨op W₂⟩ |>.toFunctor.obj (ULift.up (Discrete.mk (t ≫ ι i))) := fun t =>
    { hom := (celli.hom.as.app ⟨op W₂⟩).toNatTrans.app (ULift.up (Discrete.mk t))
      inv := (celli.inv.as.app ⟨op W₂⟩).toNatTrans.app (ULift.up (Discrete.mk t))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨op W₂⟩).toNatTrans.app (ULift.up (Discrete.mk t)))
        celli.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨op W₂⟩).toNatTrans.app (ULift.up (Discrete.mk t)))
        celli.inv_hom_id }
  let isoj : ∀ (t : W₂ ⟶ A j),
      ((o j).app ⟨op W₂⟩).toFunctor.obj
          (((a j).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk t))) ≅
        s.app ⟨op W₂⟩ |>.toFunctor.obj (ULift.up (Discrete.mk (t ≫ ι j))) := fun t =>
    { hom := (cellj.hom.as.app ⟨op W₂⟩).toNatTrans.app (ULift.up (Discrete.mk t))
      inv := (cellj.inv.as.app ⟨op W₂⟩).toNatTrans.app (ULift.up (Discrete.mk t))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨op W₂⟩).toNatTrans.app (ULift.up (Discrete.mk t)))
        cellj.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨op W₂⟩).toNatTrans.app (ULift.up (Discrete.mk t)))
        cellj.inv_hom_id }
  have hs_iso : Nonempty
      ((((ofPresheafHom (yoneda.map (β₂ ≫ ι j))).vcomp s).app
          ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 W₂))) ≅
        (((ofPresheafHom (yoneda.map (α₂ ≫ ι i))).vcomp s).app
          ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 W₂)))) :=
    ⟨(isoj β₂).symm ≪≫ h_o_eq.symm ≪≫ isoi α₂⟩
  obtain ⟨β₂', hβ₂'⟩ := (hsat j W₂ (β₂ ≫ ι j) (α₂ ≫ ι i) hs_iso).mp ⟨β₂, rfl⟩
  obtain ⟨γ, hγi, hγj⟩ := (huniv i j W₂ α₂ β₂' hβ₂'.symm).exists
  have hγq : γ ≫ q i j = ρ ≫ v := by
    apply (cancel_mono (f i j)).mp
    calc (γ ≫ q i j) ≫ f i j
        = γ ≫ πi i j ≫ qq i := by rw [Category.assoc, (hq i j).2.2.1]
      _ = α₂ ≫ qq i := by rw [← Category.assoc, hγi]
      _ = pt (yoneda.obj (U i))
            (((w i).app ⟨op W₂⟩).toFunctor.obj
              (((a i).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk α₂)))) :=
          (hpt_a i W₂ α₂).symm
      _ = pt (yoneda.obj (U i))
            (((w i).app ⟨op W₂⟩).toFunctor.obj
              (((O i).toSchPseudofunctor.map ρ.op.toLoc).toFunctor.obj zᵢ)) :=
          hom_eq (yoneda.obj (U i)) (((w i).app ⟨op W₂⟩).toFunctor.mapIso hα₂_iso).hom
      _ = ρ ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) :=
          hpt_pull T W₂ ρ zᵢ
      _ = ρ ≫ v ≫ f i j := by rw [← hvf]
      _ = (ρ ≫ v) ≫ f i j := by rw [← Category.assoc]
  have h_o_β : Nonempty
      (((o j).app ⟨op W₂⟩).toFunctor.obj
          (((a j).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk β₂'))) ≅
        ((o j).app ⟨op W₂⟩).toFunctor.obj
          (((a j).app ⟨op W₂⟩).toFunctor.obj (ULift.up (Discrete.mk β₂)))) :=
    ⟨isoj β₂' ≪≫ eqToIso (by rw [hβ₂']) ≪≫ (isoi α₂).symm ≪≫ h_o_eq⟩
  obtain ⟨e_β⟩ := ho_reflects_iso j W₂ _ _ h_o_β
  have hpt_β : β₂' ≫ qq j = β₂ ≫ qq j := by
    rw [← hpt_a j W₂ β₂', ← hpt_a j W₂ β₂]
    exact hom_eq (yoneda.obj (U j)) (((w j).app ⟨op W₂⟩).toFunctor.mapIso e_β).hom
  rw [hL, hpt_a j W₂ β₂, ← hpt_β]
  calc β₂' ≫ qq j
      = (γ ≫ πj i j) ≫ qq j := by rw [hγj]
    _ = γ ≫ q i j ≫ g i j := by rw [Category.assoc, (hq i j).2.2.2]
    _ = (γ ≫ q i j) ≫ g i j := by rw [Category.assoc]
    _ = (ρ ≫ v) ≫ g i j := by rw [hγq]
    _ = p₂ ≫ p₁ ≫ (pZ ≫ v) ≫ g i j := by simp only [ρ, π, Category.assoc]

end HodgeAtoms.Stack

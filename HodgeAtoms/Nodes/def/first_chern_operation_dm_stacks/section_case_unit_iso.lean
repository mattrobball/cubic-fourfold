module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_divisor_helpers
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.sectionOrder_zero_of_pointed_frame
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_local_unit_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
import Mathlib.CategoryTheory.Limits.Final.Type

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The rational-section representative on the whole point space given by the image of `1`
under an isomorphism `𝒪_X ≅ M`. -/
noncomputable def rationalSectionRepresentativeOfUnitIso
    {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (e : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ≅ M) :
    rationalSectionRepresentative X M :=
  let dense : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s} :=
    ⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology X),
      @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology X)⟩
  let prop := fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
    ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈
        dense.val
  let t : M.sections := M.unitHomEquiv e.hom
  let data : ((ObjectProperty.ι prop).op ⋙ M.val.presheaf ⋙
      CategoryTheory.forget AddCommGrpCat).sections :=
    (ObjectProperty.ι prop).op.sectionsPrecomp t
  rationalSectionRepresentative.mk dense data

/-- The rational section represented on the whole space by the image of `1` under an
isomorphism `𝒪_X ≅ M`. -/
noncomputable def rationalSectionOfUnitIso
    {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (e : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ≅ M) :
    rationalSection X M :=
  rationalSection.mk (rationalSectionRepresentativeOfUnitIso M e)

/-- `rationalSectionOfUnitIso` is the rational-section class of
`rationalSectionRepresentativeOfUnitIso`. -/
theorem rationalSectionOfUnitIso_eq_mk
    {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (e : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ≅ M) :
    rationalSectionOfUnitIso M e =
      rationalSection.mk (rationalSectionRepresentativeOfUnitIso M e) := by
  rfl

/-- The dense open of `rationalSectionRepresentativeOfUnitIso` is the whole point space. -/
theorem rationalSectionRepresentativeOfUnitIso_denseOpen
    {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (e : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ≅ M) :
    (rationalSectionRepresentativeOfUnitIso M e).denseOpen =
      ⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology X),
        @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology X)⟩ := by
  rfl

/-- On any étale object, the representative of `rationalSectionOfUnitIso` takes the value of
the unit section. -/
theorem rationalSectionRepresentativeOfUnitIso_sectionData
    {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (e : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ≅ M)
    (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hmem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ A.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) A.v) t ∈
        ((rationalSectionRepresentativeOfUnitIso M e).denseOpen).val) :
    (rationalSectionRepresentativeOfUnitIso M e).sectionData.val (op ⟨A, hmem⟩) =
      (M.unitHomEquiv e.hom).val (op A) := by
  rfl

/-- A section coming from an isomorphism `𝒪_X ≅ M` is a frame at every étale object. -/
theorem frame_of_unitIso
    {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (e : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ≅ M)
    (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hmem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ A.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) A.v) t ∈
        ((rationalSectionRepresentativeOfUnitIso M e).denseOpen).val) :
    let r := rationalSectionRepresentativeOfUnitIso M e
    let z : M.val.obj (op A) :=
      r.sectionData.val (op ⟨A, hmem⟩)
    ∀ m : M.val.obj (op A),
      ∃! b : (structureSheaf X.toSchPseudofunctor).obj.obj (op A), b • z = m := by
  classical
  intro r z m
  let R : Type (u + 1) := ↑((structureSheaf X.toSchPseudofunctor).obj.obj (op A))
  let eA := (SheafOfModules.evaluation (structureSheaf X.toSchPseudofunctor) (op A)).mapIso e
  let φ : (SheafOfModules.evaluation (structureSheaf X.toSchPseudofunctor) (op A)).obj
      (SheafOfModules.unit (structureSheaf X.toSchPseudofunctor)) →ₗ[R]
      M.val.obj (op A) := eA.hom.hom
  let ψ : M.val.obj (op A) →ₗ[R]
      (SheafOfModules.evaluation (structureSheaf X.toSchPseudofunctor) (op A)).obj
        (SheafOfModules.unit (structureSheaf X.toSchPseudofunctor)) := eA.inv.hom
  have hψφ : ∀ x, ψ (φ x) = x := by
    intro x
    have h2 := congrArg (fun g : _ →ₗ[_] _ => g x) (congrArg ModuleCat.Hom.hom eA.hom_inv_id)
    change ψ (φ x) = x at h2
    exact h2
  have hφψ : ∀ y, φ (ψ y) = y := by
    intro y
    have h2 := congrArg (fun g : _ →ₗ[_] _ => g y) (congrArg ModuleCat.Hom.hom eA.inv_hom_id)
    change φ (ψ y) = y at h2
    exact h2
  let oneU : (SheafOfModules.evaluation (structureSheaf X.toSchPseudofunctor) (op A)).obj
      (SheafOfModules.unit (structureSheaf X.toSchPseudofunctor)) :=
    (show R from (1 : R))
  have hz : z = φ oneU := by
    rw [show z = (rationalSectionRepresentativeOfUnitIso M e).sectionData.val
        (op ⟨A, hmem⟩) from rfl]
    rw [rationalSectionRepresentativeOfUnitIso_sectionData]
    exact SheafOfModules.unitHomEquiv_apply_coe M e.hom (op A)
  have hψz : ψ z = oneU := by
    rw [hz, hψφ]
  have hsmul1 : ∀ b : R, b • oneU = (show (SheafOfModules.evaluation
      (structureSheaf X.toSchPseudofunctor) (op A)).obj
      (SheafOfModules.unit (structureSheaf X.toSchPseudofunctor)) from b) := by
    intro b
    change b • (1 : R) = b
    rw [smul_eq_mul, mul_one]
  refine ⟨show R from ψ m, ?_, ?_⟩
  · have hbm : (show R from ψ m) • z = m := by
      rw [hz, ← map_smul φ, hsmul1 (show R from ψ m)]
      change φ (ψ m) = m
      exact hφψ m
    exact hbm
  · intro b hb
    have h := congrArg ψ hb
    change ψ (b • z) = ψ m at h
    rw [map_smul, hψz, hsmul1 b] at h
    exact h

/-- A global nowhere-vanishing section coming from an isomorphism `𝒪_X ≅ M` is nonzero as a
rational section. -/
theorem rationalSectionOfUnitIso_ne_zero
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (a : normalizationDatum X W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    (e : SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor) ≅ M)
    (D : IntegralClosedSubstack a.source) :
    rationalSectionOfUnitIso M e ≠ zeroRationalSection a.source.X M := by
  classical
  let r := rationalSectionRepresentativeOfUnitIso M e
  obtain ⟨c⟩ := sectionOrderChartEtale_exists X W a D
  refine rationalSection_mk_ne_zero_of_chart_frame a.source a.sourceWhole M r c.U c.p c.hp c.u ?_ ?_
  · intro L g l
    rw [rationalSectionRepresentativeOfUnitIso_denseOpen]
    trivial
  · intro A k m
    have hmem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ A.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) A.v) t ∈
          ((rationalSectionRepresentativeOfUnitIso M e).denseOpen).val := by
      intro T g t
      rw [rationalSectionRepresentativeOfUnitIso_denseOpen]
      trivial
    have h := frame_of_unitIso M e A hmem m
    simpa using h

/-- The section order of a rational section coming from an isomorphism `𝒪_X ≅ M` is zero along
every integral closed substack of the normalization source. -/
theorem sectionOrder_rationalSectionOfUnitIso_eq_zero
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (a : normalizationDatum X W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (e : SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor) ≅ M)
    (D : IntegralClosedSubstack a.source) :
    sectionOrder X W a M (rationalSectionOfUnitIso M e)
      (rationalSectionOfUnitIso_ne_zero X W a M e D) D = 0 := by
  classical
  let r := rationalSectionRepresentativeOfUnitIso M e
  obtain ⟨c⟩ := sectionOrderChartEtale_exists X W a D
  obtain ⟨T, t, x, hx, hgen⟩ := c.hGeneric
  refine sectionOrder_zero_of_pointed_frame X W a M (rationalSectionOfUnitIso M e)
    (rationalSectionOfUnitIso_ne_zero X W a M e D) r rfl D T t x hx c.U c.p c.hp c.u
    hgen ?_ ?_
  · intro L g l
    rw [rationalSectionRepresentativeOfUnitIso_denseOpen]
    trivial
  · intro A k m
    have hmem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ A.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) A.v) t ∈
          ((rationalSectionRepresentativeOfUnitIso M e).denseOpen).val := by
      intro T g t
      rw [rationalSectionRepresentativeOfUnitIso_denseOpen]
      trivial
    have h := frame_of_unitIso M e A hmem m
    simpa using h

end HodgeAtoms.Stack

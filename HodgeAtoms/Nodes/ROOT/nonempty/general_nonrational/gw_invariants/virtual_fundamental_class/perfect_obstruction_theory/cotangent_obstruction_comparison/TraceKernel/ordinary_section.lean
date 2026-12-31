module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_single_coevaluation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)



open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

set_option synthInstance.maxSize 512
theorem traceKernel_attach_section
    {C D : Type*} [Category* C] [Category* D] (S : C ⥤ D)
    {X Y Z : C} {A B E H : D}
    {a : A ⟶ B} {b : B ⟶ E} {c : E ⟶ H} {d : H ⟶ S.obj Y}
    {u : A ⟶ S.obj X} {e : X ⟶ Y} {g : Y ⟶ Z}
    (h : a ≫ b ≫ c ≫ d = u ≫ S.map e) :
    a ≫ b ≫ c ≫ d ≫ S.map g = u ≫ S.map (e ≫ g) := by
  rw [S.map_comp, ← Category.assoc u, ← h]
  simp only [Category.assoc]

/-- After the comparison to single complexes, coevaluation followed by a map on the second tensor factor is the single of that ordinary section under the unit identification. -/
theorem dmTraceKernel_coevaluation_section
    {Y D : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hD : IsDeligneMumford D)
    (f : StackInGroupoids.Hom D Y)
    (Ω : DifferentialStackModules Y)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y]))
      ((ihom Ω).obj (𝟙_ (DifferentialStackModules Y)))) :
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let S := DerivedCategory.singleFunctor (DifferentialStackModules Y) 0
    let T := DerivedCategory.singleFunctor (DifferentialStackModules D) 0
    let g := inducedEtaleRingedToposMorphism f hY hD
    let F := modulePullback (Ret[Y]) (Ret[D]) g
    let L := dmStackDerivedPullback f hY hD
    let W := F.obj TY
    let N := F.obj Ω
    let m : L.obj (S.obj Ω) ⟶ T.obj N := ringedToposSinglePullbackComparison g 0 Ω
    let v : L.obj (S.obj TY) ⟶ T.obj W := ringedToposSinglePullbackComparison g 0 TY
    letI := modulePullbackMonoidal (Ret[Y]) (Ret[D]) g
    letI : L.Braided := pullback_symmetric_monoidal _ _ g
    letI := (traceKernel_single_pairing (X := Y) Ω hΩ hTY).choose
    letI := L.mapExactPairing (S.obj TY) (S.obj Ω)
    ∃ p : ExactPairing TY Ω, @ExactPairing.evaluation _ _ _ TY Ω p =
        (ihom.ev Ω).app (𝟙_ (DifferentialStackModules Y)) ∧
      ∀ (hW : _root_.Flat.{1} (Ret[D]) W) (M : DifferentialStackModules D) (φ : N ⟶ M),
        η_ (L.obj (S.obj TY)) (L.obj (S.obj Ω)) ≫
          L.obj (S.obj TY) ◁ m ≫ v ▷ T.obj N ≫
          (flatSingleTensorComparison (Ret[D]) W hW 0).choose_spec.choose.hom.app N ≫ T.map (W ◁ φ) =
        (etaleDerivedTensorUnitIso D).hom ≫ T.map ((Functor.LaxMonoidal.ε F ≫
          F.map (@ExactPairing.coevaluation _ _ _ TY Ω p) ≫ Functor.OplaxMonoidal.δ F TY Ω) ≫ W ◁ φ) := by
  refine (dmTraceKernel_test_single_coevaluation hY hD f Ω hΩ hTY).imp ?_
  intro p hp
  refine ⟨hp.1, fun hW M φ => ?_⟩
  refine traceKernel_attach_section (S₀[D]) ?_
  exact hp.2 hW

/-- On a test curve the degree-zero trace, after the tensor comparison, is the single of the ordinary coevaluation followed by the identity on the pulled dual tensored with the unique ordinary differential of the test map. -/
theorem dmTraceKernel_ordinary_section
    {Y' U D X : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y') (hU : IsDeligneMumford U)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford X)
    (F : StackInGroupoids.Hom U Y') (r : StackInGroupoids.Hom D U)
    (t : StackInGroupoids.Hom D X)
    (Ω : DifferentialStackModules Y') (J : DifferentialStackModules X)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω) :
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y'))
    ∀ (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) TY),
    let pairY := (traceKernel_single_pairing (X := Y') Ω hΩ hTY).choose
    let Lr := dmStackDerivedPullback r hU hD
    let Lt := dmStackDerivedPullback t hT hD
    let f := r.vcomp F
    let W := dmModulePullbackObj hY hD f TY
    let M := dmModulePullbackObj hT hD t J
    let A := (S₀[U]).obj (dmModulePullbackObj hY hU F Ω)
    let j : Lt.obj ((S₀[X]).obj J) ⟶ (S₀[D]).obj M :=
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hD) 0 J
    let G := modulePullback (Ret[Y']) (Ret[D]) (inducedEtaleRingedToposMorphism f hY hD)
    letI := modulePullbackMonoidal (Ret[Y']) (Ret[D]) (inducedEtaleRingedToposMorphism f hY hD)
    ∃ p : ExactPairing TY Ω, @ExactPairing.evaluation _ _ _ TY Ω p =
        (ihom.ev Ω).app (𝟙_ (DifferentialStackModules Y')) ∧
    ∀ (β : Lr.obj A ⟶ Lt.obj ((S₀[X]).obj J))
      (hW : _root_.Flat.{1} (Ret[D]) W),
    let c : (S₀[D]) ⋙ tensorLeft ((S₀[D]).obj W) ≅ tensorLeft W ⋙ (S₀[D]) :=
      (flatSingleTensorComparison (Ret[D]) W hW 0).choose_spec.choose
    letI : ExactPairing ((S₀[D]).obj W) (Lr.obj A) :=
      (@traceKernel_test_pairing Y' U D F r hY hU hD Ω TY hΩ hTY pairY).choose
    let φ := (dmTraceKernel_zero_map hY hU hD hT F r t Ω J hΩ β).exists.choose
    tensorLeftHomEquiv (𝟙_ Der[D]) ((S₀[D]).obj W) (Lr.obj A) (Lt.obj ((S₀[X]).obj J))
        ((ρ_ (Lr.obj A)).hom ≫ β) ≫ (S₀[D]).obj W ◁ j ≫ c.hom.app M =
        (etaleDerivedTensorUnitIso D).hom ≫ (S₀[D]).map
          ((Functor.LaxMonoidal.ε G ≫ G.map (@ExactPairing.coevaluation _ _ _ TY Ω p) ≫
            Functor.OplaxMonoidal.δ G TY Ω) ≫ W ◁ φ) := by
  refine fun hTY => (dmTraceKernel_coevaluation_section hY hD (r.vcomp F) Ω hΩ hTY).imp ?_
  intro p hp
  refine ⟨hp.1, fun β hW => ?_⟩
  obtain ⟨ψ, hψ, hz⟩ := @dmTraceKernel_zero_section Y' U D X hY hU hD hT F r t Ω _ J hΩ hTY
    (traceKernel_single_pairing (X := Y') Ω hΩ hTY).choose β hW
  have he := (dmTraceKernel_zero_map hY hU hD hT F r t Ω J hΩ β).unique
    hψ (dmTraceKernel_zero_map hY hU hD hT F r t Ω J hΩ β).exists.choose_spec
  subst ψ
  exact hz.trans (hp.2 hW _ _)

end HodgeAtoms.Stack

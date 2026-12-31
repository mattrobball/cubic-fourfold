module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_comparison_public.SmoothAmbientConeComparisonWitness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonTotal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionInduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.cone_setup
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

open SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory ConeQuotientSetup.Q_locallySmall


/-- In Cat-valued pseudofunctors the identity transformations compose strictly. -/
lemma strongTrans_id_both {C : Type*} [Bicategory C] {P Q : C ⥤ᵖ Cat.{1,1}}
    (a : Pseudofunctor.StrongTrans P Q) : 𝟙 P ≫ a ≫ 𝟙 Q = a := by
  have hc : @(𝟙 P ≫ a ≫ 𝟙 Q).naturality = @a.naturality := by
    funext T U f
    apply CategoryTheory.Iso.ext
    ext x
    simp only [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.id_naturality_hom_app]
    have cancel {A B : Type 1} [Category.{1} A] [Category.{1} B] (F : A ⥤ B)
        {v : A} {w : B} (k : F.obj v ⟶ w) :
        F.map (𝟙 v) ≫ k ≫ 𝟙 w = k := by rw [F.map_id, Category.id_comp, Category.comp_id]
    exact cancel ((a ≫ 𝟙 Q).app U).toFunctor (v := (P.map f).toFunctor.obj x)
      ((a.naturality f).hom.toNatTrans.app x)
  suffices ∀ (u : Pseudofunctor.StrongTrans P Q) (ha : u.app = a.app)
      (_ : HEq (@u.naturality) (@a.naturality)), u = a from
    this (𝟙 P ≫ a ≫ 𝟙 Q) rfl (heq_of_eq hc)
  clear hc
  intro u ha hn
  cases a
  cases u
  dsimp only at ha hn
  cases ha
  cases eq_of_heq hn
  rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Assemble the action, total-category and algebraicity clauses over arbitrary
quotient setups. -/
theorem quotientPresentationOfSetup {W : Scheme.{0}} (setup' setup : ConeQuotientSetup W)
    (cmp : ConeQuotientComparison setup' setup)
    (atlas : ∀ S : ConeQuotientSetup W, ∃ a : Cones.EquivariantMorphism
      S.coneScaling.1 S.quotientAction, a.φ = S.atlasTrans)
    (triv : ∀ (S : ConeQuotientSetup W) (T : Scheme.{0}) (g : T ⟶ W) (c : Over.mk g ⟶ S.H),
    ∃ z : S.Q.obj ⟨op (Over.mk g)⟩,
      Nonempty ((S.atlasTrans.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c.left⟩⟩) ≅
        (S.fibFunctor (Over.mk g)).obj z) ∧
      Nonempty (QuotientObject.Trivialization (Scheme.fppfTopology.over W) S.A S.B S.δ
        (Over.mk g) ((S.incl.app ⟨op (Over.mk g)⟩).toFunctor.obj z) (S.jB (Over.mk g) c)))
    (lift : ∀ (S' S : ConeQuotientSetup W) (D : ConeQuotientComparison S' S),
      ∃ g : Cones.EquivariantMorphism S'.quotientAction S.quotientAction, g.φ = D.G_phi)
    (F : Pseudofunctor.StrongTrans setup'.Q setup.Q) (hF : F = cmp.F) :
    let J := Scheme.fppfTopology.over W
    let one := Over.mk (𝟙 W)
    let linePt := fun (T : Over W) (r : Γ(T.left, ⊤)) =>
      (show T ⟶ RelativeLine W from
        Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _))
    let sheafify := (fppfOver_sheafify_and_locallyBijective W).1
    let locallyBijective := (fppfOver_sheafify_and_locallyBijective W).2
    F.vcomp setup.incl = setup'.incl.vcomp cmp.push ∧ setup'.Q.IsStack J ∧ setup.Q.IsStack J ∧
    ∃ (small' : ∀ T, LocallySmall.{0} (setup'.Q.obj T))
      (small : ∀ T, LocallySmall.{0} (setup.Q.obj T)),
    letI : ∀ T, LocallySmall.{0} (setup'.Q.obj T) := small'
    letI : ∀ T, LocallySmall.{0} (setup.Q.obj T) := small
    let Q₀' : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{0, 1} := Pseudofunctor.shrinkHoms setup'.Q
    let Q₀ : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{0, 1} := Pseudofunctor.shrinkHoms setup.Q
    ∃ (hG' : ∀ T : (Over W)ᵒᵖ, IsGroupoid (Q₀'.obj ⟨T⟩))
      (hG : ∀ T : (Over W)ᵒᵖ, IsGroupoid (Q₀.obj ⟨T⟩))
      (hQ' : Q₀'.IsStack J) (hQ : Q₀.IsStack J),
    let Z' := StackOver.ofSlice Q₀' hG' hQ'
    let Z := StackOver.ofSlice Q₀ hG hQ
    let totalCompare' := sliceExtensionTotalComparison Q₀' ⋙ shrinkHomsTotalComparison setup'.Q
    let totalCompare := sliceExtensionTotalComparison Q₀ ⋙ shrinkHomsTotalComparison setup.Q
    let X := schemeStack W
    let πX := HodgeAtoms.schemeStackMap (𝟙 W)
    let point := fun {T Y : Scheme.{0}} (c : T ⟶ Y) =>
      (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from
        (⟨⟨c⟩⟩ : ULift.{1} (Discrete (T ⟶ Y))))
    let IsGradedScaling := fun (H : Over W) (vertex : one ⟶ H)
        (scale : RelativeLine W ⨯ H ⟶ H)
        (action : Cones.PointedContractingA1Action X (schemeStack H.left)
          (HodgeAtoms.schemeStackMap H.hom) πX) =>
      action.zeroSection = HodgeAtoms.schemeStackMap vertex.left ∧
      ∀ (T : Over W) (r : Γ(T.left, ⊤)) (c : T ⟶ H),
        (action.m T.left r).obj (point c.left) = point (Act scale (linePt T r) c).left
    IsAlgebraicStack Z'.X ∧ IsAlgebraicStack Z.X ∧
    ∃ (action' : Cones.PointedContractingA1Action X Z'.X Z'.toBase πX)
      (action : Cones.PointedContractingA1Action X Z.X Z.toBase πX)
      (scaling' : Cones.PointedContractingA1Action X (schemeStack setup'.H.left)
        (HodgeAtoms.schemeStackMap setup'.H.hom) πX)
      (scaling : Cones.PointedContractingA1Action X (schemeStack setup.H.left)
        (HodgeAtoms.schemeStackMap setup.H.hom) πX)
      (atlas' : Cones.EquivariantMorphism scaling' action')
      (atlas : Cones.EquivariantMorphism scaling action)
      (G : Cones.EquivariantMorphism action' action),
    IsGradedScaling setup'.H setup'.zero setup'.scale scaling' ∧
    IsGradedScaling setup.H setup.zero setup.scale scaling ∧
    IsRepresentableWith (HoldsViaSome @Smooth) atlas'.φ ∧
    IsRepresentableWith (HoldsViaSome @Surjective) atlas'.φ ∧
    IsRepresentableWith (HoldsViaSome @Smooth) atlas.φ ∧
    IsRepresentableWith (HoldsViaSome @Surjective) atlas.φ ∧
    (∃ comparison :
      totalCompare' ⋙ Pseudofunctor.CoGrothendieck.map F ≅
        Pseudofunctor.CoGrothendieck.map G.φ ⋙ totalCompare,
      ∀ x, Functor.IsHomLift (Over.forget W) (𝟙 x.base) (comparison.hom.app x).base) ∧
    (∀ T : Scheme.{0}, (G.φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
    @IsInducedQuotientScalarAction W setup'.Q small' setup'.A setup'.B setup'.δ setup'.incl setup'.V setup'.I setup'.eA setup'.eB
      sheafify locallyBijective hG' hQ' action' ∧
    @IsInducedQuotientScalarAction W setup.Q small setup.A setup.B setup.δ setup.incl setup.V setup.I setup.eA setup.eB
      sheafify locallyBijective hG hQ action ∧
    ∀ (T : Scheme.{0}) (g : T ⟶ W),
      let T₀ := Over.mk g
      let fibre' := ShrinkHoms.functor (setup'.Q.obj ⟨op T₀⟩) ⋙ inclFibre (F := Q₀') T g
      let fibre := ShrinkHoms.functor (setup.Q.obj ⟨op T₀⟩) ⋙ inclFibre (F := Q₀) T g
      let inclₜ' := (setup'.incl.app ⟨op T₀⟩).toFunctor
      let inclₜ := (setup.incl.app ⟨op T₀⟩).toFunctor
      (∀ c : T₀ ⟶ setup'.H, ∃ z : setup'.Q.obj ⟨op T₀⟩,
        Nonempty ((atlas'.φ.app ⟨op T⟩).toFunctor.obj (point c.left) ≅ fibre'.obj z) ∧
        Nonempty (QuotientObject.Trivialization J setup'.A setup'.B setup'.δ T₀ (inclₜ'.obj z) (setup'.jB T₀ c))) ∧
      (∀ c : T₀ ⟶ setup.H, ∃ z : setup.Q.obj ⟨op T₀⟩,
        Nonempty ((atlas.φ.app ⟨op T⟩).toFunctor.obj (point c.left) ≅ fibre.obj z) ∧
        Nonempty (QuotientObject.Trivialization J setup.A setup.B setup.δ T₀ (inclₜ.obj z) (setup.jB T₀ c))) := by
  intro J one linePt sheafify locallyBijective
  obtain ⟨atl', ha'⟩ := atlas setup'
  obtain ⟨atl, ha⟩ := atlas setup
  obtain ⟨G, hG⟩ := lift setup' setup cmp
  refine ⟨?_, setup'.Q_isStack, setup.Q_isStack,
    setup'.Q_locallySmall, setup.Q_locallySmall, ?_⟩
  · rw [hF]
    exact cmp.F_vcomp_incl
  refine ⟨setup'.Q₀_isGroupoid, setup.Q₀_isGroupoid, setup'.Q₀_isStack, setup.Q₀_isStack,
    setup'.Z_isAlgebraicStack, setup.Z_isAlgebraicStack, ?_⟩
  refine ⟨setup'.quotientAction, setup.quotientAction, setup'.coneScaling.1, setup.coneScaling.1,
    atl', atl, G, setup'.coneScaling.2, setup.coneScaling.2, ?_, ?_, ?_, ?_, ?_, ?_,
    setup'.quotientAction_isInduced, setup.quotientAction_isInduced, ?_⟩
  · rw [ha']
    exact setup'.atlas_isSmooth
  · rw [ha']
    exact setup'.atlas_isSurjective
  · rw [ha]
    exact setup.atlas_isSmooth
  · rw [ha]
    exact setup.atlas_isSurjective
  · rw [hF, hG]
    exact cmp.G_phi_totalComparison
  · rw [hG]
    exact cmp.G_phi_isEquivalence
  · rw [ha', ha]
    exact fun T g => ⟨triv setup' T g, triv setup T g⟩

/-- The inclusion, algebraicity, scaling and trivialization requirements
on the two quotient stacks and their comparison. -/
def QuotientPresentationTail (W : Scheme.{0}) (C' D : Over W)
    (zeroC' : Over.mk (𝟙 W) ⟶ C') (zeroD : Over.mk (𝟙 W) ⟶ D)
    (scaleC' : RelativeLine W ⨯ C' ⟶ C') (scaleD : RelativeLine W ⨯ D ⟶ D)
    (V' I' Vh Ih : W.Modules)
    (sourceA sourceB targetA targetB : Sheaf (Scheme.fppfTopology.over W) AddCommGrpCat.{0})
    (δ' : sourceA ⟶ sourceB) (δ : targetA ⟶ targetB)
    (eA' : sourceA.obj ⋙ forget AddCommGrpCat ≅ LinearForms V' (UnitModule W))
    (eB' : sourceB.obj ⋙ forget AddCommGrpCat ≅ LinearForms I' (UnitModule W))
    (eA : targetA.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vh (UnitModule W))
    (eB : targetB.obj ⋙ forget AddCommGrpCat ≅ LinearForms Ih (UnitModule W))
    (jB' : ∀ T : Over W, (T ⟶ C') → sourceB.obj.obj (op T))
    (jB : ∀ T : Over W, (T ⟶ D) → targetB.obj.obj (op T))
    (Q' Q : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (incl' : Pseudofunctor.StrongTrans Q' (abelianQuotientStack (Scheme.fppfTopology.over W) sourceA sourceB δ'))
    (incl : Pseudofunctor.StrongTrans Q (abelianQuotientStack (Scheme.fppfTopology.over W) targetA targetB δ))
    (push : Pseudofunctor.StrongTrans (abelianQuotientStack (Scheme.fppfTopology.over W) sourceA sourceB δ')
      (abelianQuotientStack (Scheme.fppfTopology.over W) targetA targetB δ))
    (F : Pseudofunctor.StrongTrans Q' Q)
    (sheafify : ∀ T : Over W, HasWeakSheafify ((Scheme.fppfTopology.over W).over T) (Type 0))
    (locallyBijective : ∀ T : Over W, ((Scheme.fppfTopology.over W).over T).WEqualsLocallyBijective (Type 0)) : Prop :=
  let J := Scheme.fppfTopology.over W
  let one := Over.mk (𝟙 W)
  let linePt := fun (T : Over W) (r : Γ(T.left, ⊤)) =>
    (show T ⟶ RelativeLine W from
      Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _))
  F.vcomp incl = incl'.vcomp push ∧ Q'.IsStack J ∧ Q.IsStack J ∧
  ∃ (small' : ∀ T, LocallySmall.{0} (Q'.obj T))
    (small : ∀ T, LocallySmall.{0} (Q.obj T)),
  letI : ∀ T, LocallySmall.{0} (Q'.obj T) := small'
  letI : ∀ T, LocallySmall.{0} (Q.obj T) := small
  let Q₀' : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{0, 1} := Pseudofunctor.shrinkHoms Q'
  let Q₀ : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{0, 1} := Pseudofunctor.shrinkHoms Q
  ∃ (hG' : ∀ T : (Over W)ᵒᵖ, IsGroupoid (Q₀'.obj ⟨T⟩))
    (hG : ∀ T : (Over W)ᵒᵖ, IsGroupoid (Q₀.obj ⟨T⟩))
    (hQ' : Q₀'.IsStack J) (hQ : Q₀.IsStack J),
  let Z' := StackOver.ofSlice Q₀' hG' hQ'
  let Z := StackOver.ofSlice Q₀ hG hQ
  let totalCompare' := sliceExtensionTotalComparison Q₀' ⋙ shrinkHomsTotalComparison Q'
  let totalCompare := sliceExtensionTotalComparison Q₀ ⋙ shrinkHomsTotalComparison Q
  let X := schemeStack W
  let πX := HodgeAtoms.schemeStackMap (𝟙 W)
  let point := fun {T Y : Scheme.{0}} (c : T ⟶ Y) =>
    (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from
      (⟨⟨c⟩⟩ : ULift.{1} (Discrete (T ⟶ Y))))
  let IsGradedScaling := fun (H : Over W) (vertex : one ⟶ H)
      (scale : RelativeLine W ⨯ H ⟶ H)
      (action : Cones.PointedContractingA1Action X (schemeStack H.left)
        (HodgeAtoms.schemeStackMap H.hom) πX) =>
    action.zeroSection = HodgeAtoms.schemeStackMap vertex.left ∧
    ∀ (T : Over W) (r : Γ(T.left, ⊤)) (c : T ⟶ H),
      (action.m T.left r).obj (point c.left) = point (Act scale (linePt T r) c).left
  IsAlgebraicStack Z'.X ∧ IsAlgebraicStack Z.X ∧
  ∃ (action' : Cones.PointedContractingA1Action X Z'.X Z'.toBase πX)
    (action : Cones.PointedContractingA1Action X Z.X Z.toBase πX)
    (scaling' : Cones.PointedContractingA1Action X (schemeStack C'.left)
      (HodgeAtoms.schemeStackMap C'.hom) πX)
    (scaling : Cones.PointedContractingA1Action X (schemeStack D.left)
      (HodgeAtoms.schemeStackMap D.hom) πX)
    (atlas' : Cones.EquivariantMorphism scaling' action')
    (atlas : Cones.EquivariantMorphism scaling action)
    (G : Cones.EquivariantMorphism action' action),
  IsGradedScaling C' zeroC' scaleC' scaling' ∧
  IsGradedScaling D zeroD scaleD scaling ∧
  IsRepresentableWith (HoldsViaSome @Smooth) atlas'.φ ∧
  IsRepresentableWith (HoldsViaSome @Surjective) atlas'.φ ∧
  IsRepresentableWith (HoldsViaSome @Smooth) atlas.φ ∧
  IsRepresentableWith (HoldsViaSome @Surjective) atlas.φ ∧
  (∃ comparison :
    totalCompare' ⋙ Pseudofunctor.CoGrothendieck.map F ≅
      Pseudofunctor.CoGrothendieck.map G.φ ⋙ totalCompare,
    ∀ x, Functor.IsHomLift (Over.forget W) (𝟙 x.base) (comparison.hom.app x).base) ∧
  (∀ T : Scheme.{0}, (G.φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
  @IsInducedQuotientScalarAction W Q' small' sourceA sourceB δ' incl' V' I' eA' eB'
    sheafify locallyBijective hG' hQ' action' ∧
  @IsInducedQuotientScalarAction W Q small targetA targetB δ incl Vh Ih eA eB
    sheafify locallyBijective hG hQ action ∧
  ∀ (T : Scheme.{0}) (g : T ⟶ W),
    let T₀ := Over.mk g
    let fibre' := ShrinkHoms.functor (Q'.obj ⟨op T₀⟩) ⋙ inclFibre (F := Q₀') T g
    let fibre := ShrinkHoms.functor (Q.obj ⟨op T₀⟩) ⋙ inclFibre (F := Q₀) T g
    let inclₜ' := (incl'.app ⟨op T₀⟩).toFunctor
    let inclₜ := (incl.app ⟨op T₀⟩).toFunctor
    (∀ c : T₀ ⟶ C', ∃ z : Q'.obj ⟨op T₀⟩,
      Nonempty ((atlas'.φ.app ⟨op T⟩).toFunctor.obj (point c.left) ≅ fibre'.obj z) ∧
      Nonempty (QuotientObject.Trivialization J sourceA sourceB δ' T₀ (inclₜ'.obj z) (jB' T₀ c))) ∧
    (∀ c : T₀ ⟶ D, ∃ z : Q.obj ⟨op T₀⟩,
      Nonempty ((atlas.φ.app ⟨op T⟩).toFunctor.obj (point c.left) ≅ fibre.obj z) ∧
      Nonempty (QuotientObject.Trivialization J targetA targetB δ T₀ (inclₜ.obj z) (jB T₀ c)))

theorem quotientPresentationTail_of_setup {W : Scheme.{0}} (setup' setup : ConeQuotientSetup W)
    (cmp : ConeQuotientComparison setup' setup)
    (atlas : ∀ S : ConeQuotientSetup W, ∃ a : Cones.EquivariantMorphism
      S.coneScaling.1 S.quotientAction, a.φ = S.atlasTrans)
    (triv : ∀ (S : ConeQuotientSetup W) (T : Scheme.{0}) (g : T ⟶ W) (c : Over.mk g ⟶ S.H),
    ∃ z : S.Q.obj ⟨op (Over.mk g)⟩,
      Nonempty ((S.atlasTrans.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c.left⟩⟩) ≅
        (S.fibFunctor (Over.mk g)).obj z) ∧
      Nonempty (QuotientObject.Trivialization (Scheme.fppfTopology.over W) S.A S.B S.δ
        (Over.mk g) ((S.incl.app ⟨op (Over.mk g)⟩).toFunctor.obj z) (S.jB (Over.mk g) c)))
    (lift : ∀ (S' S : ConeQuotientSetup W) (D : ConeQuotientComparison S' S),
      ∃ g : Cones.EquivariantMorphism S'.quotientAction S.quotientAction, g.φ = D.G_phi)
    (F : Pseudofunctor.StrongTrans setup'.Q setup.Q) (hF : F = cmp.F) :
    QuotientPresentationTail W setup'.H setup.H setup'.zero setup.zero setup'.scale setup.scale
      setup'.V setup'.I setup.V setup.I setup'.A setup'.B setup.A setup.B setup'.δ setup.δ
      setup'.eA setup'.eB setup.eA setup.eB setup'.jB setup.jB setup'.Q setup.Q setup'.incl setup.incl
      cmp.push F (fppfOver_sheafify_and_locallyBijective W).1
      (fppfOver_sheafify_and_locallyBijective W).2 :=
  quotientPresentationOfSetup setup' setup cmp atlas triv lift F hF

/-- Core existential conclusion of `smooth_ambient_cone_quotient_equivalence`. -/
def QuotientPresentationCore (W : Scheme.{0}) (C' D : Over W)
    (zeroC' : Over.mk (𝟙 W) ⟶ C') (zeroD : Over.mk (𝟙 W) ⟶ D)
    (scaleC' : RelativeLine W ⨯ C' ⟶ C') (scaleD : RelativeLine W ⨯ D ⟶ D)
    (V' I' Vh Ih : W.Modules)
    (sourceA sourceB targetA targetB : Sheaf (Scheme.fppfTopology.over W) AddCommGrpCat.{0})
    (δ' : sourceA ⟶ sourceB) (δ : targetA ⟶ targetB)
    (eA' : sourceA.obj ⋙ forget AddCommGrpCat ≅ LinearForms V' (UnitModule W))
    (eB' : sourceB.obj ⋙ forget AddCommGrpCat ≅ LinearForms I' (UnitModule W))
    (eA : targetA.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vh (UnitModule W))
    (eB : targetB.obj ⋙ forget AddCommGrpCat ≅ LinearForms Ih (UnitModule W))
    (jB' : ∀ T : Over W, (T ⟶ C') → sourceB.obj.obj (op T))
    (jB : ∀ T : Over W, (T ⟶ D) → targetB.obj.obj (op T))

    (φ₀ : sourceA ⟶ targetA) (φ₁ : sourceB ⟶ targetB) (comm : δ' ≫ φ₁ = φ₀ ≫ δ) : Prop :=
    let J := Scheme.fppfTopology.over W
    ∃ (source target : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{1, 1})
      (quotientMap : source ⟶ target)
      (presentation : SmoothAmbientConeQuotientPresentation W source target),
      (∀ Y, (quotientMap.app Y).toFunctor.IsEquivalence) ∧
      (∃ (sheafify : ∀ T : Over W, HasWeakSheafify (J.over T) (Type 0))
        (locallyBijective : ∀ T : Over W, (J.over T).WEqualsLocallyBijective (Type 0)),
      let Q' := normalConeQuotientSubstack J sourceA sourceB δ' (yoneda.obj C') jB'
      let Q := normalConeQuotientSubstack J targetA targetB δ (yoneda.obj D) jB
      let incl' : Pseudofunctor.StrongTrans Q' (abelianQuotientStack J sourceA sourceB δ') :=
        let property := normalConeObjectProperty J sourceA sourceB δ' (yoneda.obj C') jB'
        letI : property.IsClosedUnderMapObj :=
          ⟨fun {_ _ x} hx m =>
            (normalConeObjectProperty_prop J sourceA sourceB δ' (yoneda.obj C') jB' _ _).mpr
              (NormalConeFactors_pullback J sourceA sourceB δ' (yoneda.obj C') jB' m.as.unop x
                ((normalConeObjectProperty_prop J sourceA sourceB δ' (yoneda.obj C') jB' _ _).mp hx))⟩
        property.ι
      let incl : Pseudofunctor.StrongTrans Q (abelianQuotientStack J targetA targetB δ) :=
        let property := normalConeObjectProperty J targetA targetB δ (yoneda.obj D) jB
        letI : property.IsClosedUnderMapObj :=
          ⟨fun {_ _ x} hx m =>
            (normalConeObjectProperty_prop J targetA targetB δ (yoneda.obj D) jB _ _).mpr
              (NormalConeFactors_pullback J targetA targetB δ (yoneda.obj D) jB m.as.unop x
                ((normalConeObjectProperty_prop J targetA targetB δ (yoneda.obj D) jB _ _).mp hx))⟩
        property.ι
      letI : ∀ T : Over W, HasWeakSheafify (J.over T) (Type 0) := sheafify
      letI : ∀ T : Over W, (J.over T).WEqualsLocallyBijective (Type 0) := locallyBijective
      ∃ (G : QuotientObject.MonoidalStackMorphism J sourceA sourceB targetA targetB δ' δ
        (Classical.choose (abelianQuotientStack_picardStructure J sourceA sourceB δ'))
        (Classical.choose (abelianQuotientStack_picardStructure J targetA targetB δ))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J sourceA sourceB δ')))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J targetA targetB δ)))),
      let push := G.trans φ₀ φ₁ comm
      ∃ (es : source = Q') (et : target = Q),
        let F : Pseudofunctor.StrongTrans Q' Q :=
          eqToHom es.symm ≫ quotientMap ≫ eqToHom et
        presentation = {
          V' := V'
          I' := I'
          V := Vh
          I := Ih
          A' := sourceA
          B' := sourceB
          A := targetA
          B := targetB
          formsA' := eA'
          formsB' := eB'
          formsA := eA
          formsB := eB
          δ' := δ'
          δ := δ
          tangent := φ₀
          conormal := φ₁
          commutes := comm
          sourceCone := yoneda.obj C'
          sourceConeMap := jB'
          sourceIsConeQuotient := es
          targetCone := yoneda.obj D
          targetConeMap := jB
          targetIsConeQuotient := et
          sourceInclusion := eqToHom es ≫ incl'
          sourceInclusionIsCanonical := rfl
          targetInclusion := eqToHom et ≫ incl
          targetInclusionIsCanonical := rfl
          sheafify := sheafify
          locallyBijective := locallyBijective
        } ∧
        QuotientPresentationTail W C' D zeroC' zeroD scaleC' scaleD V' I' Vh Ih
          sourceA sourceB targetA targetB δ' δ eA' eB' eA eB jB' jB Q' Q incl' incl
          push F sheafify locallyBijective) ∧
      presentation.V' = V' ∧ presentation.I' = I' ∧
      presentation.V = Vh ∧ presentation.I = Ih ∧
      presentation.A' = sourceA ∧ presentation.B' = sourceB ∧
      presentation.A = targetA ∧ presentation.B = targetB ∧
      HEq presentation.formsA' eA' ∧ HEq presentation.formsB' eB' ∧
      HEq presentation.formsA eA ∧ HEq presentation.formsB eB ∧
      HEq presentation.δ' δ' ∧ HEq presentation.δ δ ∧
      presentation.sourceCone = yoneda.obj C' ∧
      presentation.targetCone = yoneda.obj D ∧
      HEq presentation.sourceConeMap jB' ∧
      HEq presentation.targetConeMap jB

/-- Unfolding lemma for `QuotientPresentationCore` and `QuotientPresentationTail`. -/
lemma QuotientPresentationCore.unfold {W : Scheme.{0}} {C' D : Over W}
    {zeroC' : Over.mk (𝟙 W) ⟶ C'} {zeroD : Over.mk (𝟙 W) ⟶ D}
    {scaleC' : RelativeLine W ⨯ C' ⟶ C'} {scaleD : RelativeLine W ⨯ D ⟶ D}
    {V' I' Vh Ih : W.Modules}
    {sourceA sourceB targetA targetB : Sheaf (Scheme.fppfTopology.over W) AddCommGrpCat.{0}}
    {δ' : sourceA ⟶ sourceB} {δ : targetA ⟶ targetB}
    {eA' : sourceA.obj ⋙ forget AddCommGrpCat ≅ LinearForms V' (UnitModule W)}
    {eB' : sourceB.obj ⋙ forget AddCommGrpCat ≅ LinearForms I' (UnitModule W)}
    {eA : targetA.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vh (UnitModule W)}
    {eB : targetB.obj ⋙ forget AddCommGrpCat ≅ LinearForms Ih (UnitModule W)}
    {jB' : ∀ T : Over W, (T ⟶ C') → sourceB.obj.obj (op T)}
    {jB : ∀ T : Over W, (T ⟶ D) → targetB.obj.obj (op T)}
    {φ₀ : sourceA ⟶ targetA} {φ₁ : sourceB ⟶ targetB} {comm : δ' ≫ φ₁ = φ₀ ≫ δ}
    (h : QuotientPresentationCore W C' D zeroC' zeroD scaleC' scaleD V' I' Vh Ih
      sourceA sourceB targetA targetB δ' δ eA' eB' eA eB jB' jB φ₀ φ₁ comm) :
    let J := Scheme.fppfTopology.over W
    let one := Over.mk (𝟙 W)
    let linePt := fun (T : Over W) (r : Γ(T.left, ⊤)) =>
      (show T ⟶ RelativeLine W from
        Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _))
    ∃ (source target : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{1, 1})
      (quotientMap : source ⟶ target)
      (presentation : SmoothAmbientConeQuotientPresentation W source target),
      (∀ Y, (quotientMap.app Y).toFunctor.IsEquivalence) ∧
      (∃ (sheafify : ∀ T : Over W, HasWeakSheafify (J.over T) (Type 0))
        (locallyBijective : ∀ T : Over W, (J.over T).WEqualsLocallyBijective (Type 0)),
      let Q' := normalConeQuotientSubstack J sourceA sourceB δ' (yoneda.obj C') jB'
      let Q := normalConeQuotientSubstack J targetA targetB δ (yoneda.obj D) jB
      let incl' : Pseudofunctor.StrongTrans Q' (abelianQuotientStack J sourceA sourceB δ') :=
        let property := normalConeObjectProperty J sourceA sourceB δ' (yoneda.obj C') jB'
        letI : property.IsClosedUnderMapObj :=
          ⟨fun {_ _ x} hx m =>
            (normalConeObjectProperty_prop J sourceA sourceB δ' (yoneda.obj C') jB' _ _).mpr
              (NormalConeFactors_pullback J sourceA sourceB δ' (yoneda.obj C') jB' m.as.unop x
                ((normalConeObjectProperty_prop J sourceA sourceB δ' (yoneda.obj C') jB' _ _).mp hx))⟩
        property.ι
      let incl : Pseudofunctor.StrongTrans Q (abelianQuotientStack J targetA targetB δ) :=
        let property := normalConeObjectProperty J targetA targetB δ (yoneda.obj D) jB
        letI : property.IsClosedUnderMapObj :=
          ⟨fun {_ _ x} hx m =>
            (normalConeObjectProperty_prop J targetA targetB δ (yoneda.obj D) jB _ _).mpr
              (NormalConeFactors_pullback J targetA targetB δ (yoneda.obj D) jB m.as.unop x
                ((normalConeObjectProperty_prop J targetA targetB δ (yoneda.obj D) jB _ _).mp hx))⟩
        property.ι
      letI : ∀ T : Over W, HasWeakSheafify (J.over T) (Type 0) := sheafify
      letI : ∀ T : Over W, (J.over T).WEqualsLocallyBijective (Type 0) := locallyBijective
      ∃ (G : QuotientObject.MonoidalStackMorphism J sourceA sourceB targetA targetB δ' δ
        (Classical.choose (abelianQuotientStack_picardStructure J sourceA sourceB δ'))
        (Classical.choose (abelianQuotientStack_picardStructure J targetA targetB δ))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J sourceA sourceB δ')))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J targetA targetB δ)))),
      let push := G.trans φ₀ φ₁ comm
      ∃ (es : source = Q') (et : target = Q),
        let F : Pseudofunctor.StrongTrans Q' Q :=
          eqToHom es.symm ≫ quotientMap ≫ eqToHom et
        presentation = {
          V' := V'
          I' := I'
          V := Vh
          I := Ih
          A' := sourceA
          B' := sourceB
          A := targetA
          B := targetB
          formsA' := eA'
          formsB' := eB'
          formsA := eA
          formsB := eB
          δ' := δ'
          δ := δ
          tangent := φ₀
          conormal := φ₁
          commutes := comm
          sourceCone := yoneda.obj C'
          sourceConeMap := jB'
          sourceIsConeQuotient := es
          targetCone := yoneda.obj D
          targetConeMap := jB
          targetIsConeQuotient := et
          sourceInclusion := eqToHom es ≫ incl'
          sourceInclusionIsCanonical := rfl
          targetInclusion := eqToHom et ≫ incl
          targetInclusionIsCanonical := rfl
          sheafify := sheafify
          locallyBijective := locallyBijective
        } ∧
        F.vcomp incl = incl'.vcomp push ∧ Q'.IsStack J ∧ Q.IsStack J ∧
        ∃ (small' : ∀ T, LocallySmall.{0} (Q'.obj T))
          (small : ∀ T, LocallySmall.{0} (Q.obj T)),
        letI : ∀ T, LocallySmall.{0} (Q'.obj T) := small'
        letI : ∀ T, LocallySmall.{0} (Q.obj T) := small
        let Q₀' : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{0, 1} := Pseudofunctor.shrinkHoms Q'
        let Q₀ : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{0, 1} := Pseudofunctor.shrinkHoms Q
        ∃ (hG' : ∀ T : (Over W)ᵒᵖ, IsGroupoid (Q₀'.obj ⟨T⟩))
          (hG : ∀ T : (Over W)ᵒᵖ, IsGroupoid (Q₀.obj ⟨T⟩))
          (hQ' : Q₀'.IsStack J) (hQ : Q₀.IsStack J),
        let Z' := StackOver.ofSlice Q₀' hG' hQ'
        let Z := StackOver.ofSlice Q₀ hG hQ
        let totalCompare' := sliceExtensionTotalComparison Q₀' ⋙ shrinkHomsTotalComparison Q'
        let totalCompare := sliceExtensionTotalComparison Q₀ ⋙ shrinkHomsTotalComparison Q
        let X := schemeStack W
        let πX := HodgeAtoms.schemeStackMap (𝟙 W)
        let point := fun {T Y : Scheme.{0}} (c : T ⟶ Y) =>
          (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from
            (⟨⟨c⟩⟩ : ULift.{1} (Discrete (T ⟶ Y))))
        let IsGradedScaling := fun (H : Over W) (vertex : one ⟶ H)
            (scale : RelativeLine W ⨯ H ⟶ H)
            (action : Cones.PointedContractingA1Action X (schemeStack H.left)
              (HodgeAtoms.schemeStackMap H.hom) πX) =>
          action.zeroSection = HodgeAtoms.schemeStackMap vertex.left ∧
          ∀ (T : Over W) (r : Γ(T.left, ⊤)) (c : T ⟶ H),
            (action.m T.left r).obj (point c.left) = point (Act scale (linePt T r) c).left
        IsAlgebraicStack Z'.X ∧ IsAlgebraicStack Z.X ∧
        ∃ (action' : Cones.PointedContractingA1Action X Z'.X Z'.toBase πX)
          (action : Cones.PointedContractingA1Action X Z.X Z.toBase πX)
          (scaling' : Cones.PointedContractingA1Action X (schemeStack C'.left)
            (HodgeAtoms.schemeStackMap C'.hom) πX)
          (scaling : Cones.PointedContractingA1Action X (schemeStack D.left)
            (HodgeAtoms.schemeStackMap D.hom) πX)
          (atlas' : Cones.EquivariantMorphism scaling' action')
          (atlas : Cones.EquivariantMorphism scaling action)
          (G : Cones.EquivariantMorphism action' action),
        IsGradedScaling C' zeroC' scaleC' scaling' ∧
        IsGradedScaling D zeroD scaleD scaling ∧
        IsRepresentableWith (HoldsViaSome @Smooth) atlas'.φ ∧
        IsRepresentableWith (HoldsViaSome @Surjective) atlas'.φ ∧
        IsRepresentableWith (HoldsViaSome @Smooth) atlas.φ ∧
        IsRepresentableWith (HoldsViaSome @Surjective) atlas.φ ∧
        (∃ comparison :
          totalCompare' ⋙ Pseudofunctor.CoGrothendieck.map F ≅
            Pseudofunctor.CoGrothendieck.map G.φ ⋙ totalCompare,
          ∀ x, Functor.IsHomLift (Over.forget W) (𝟙 x.base) (comparison.hom.app x).base) ∧
        (∀ T : Scheme.{0}, (G.φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        @IsInducedQuotientScalarAction W Q' small' sourceA sourceB δ' incl' V' I' eA' eB'
          sheafify locallyBijective hG' hQ' action' ∧
        @IsInducedQuotientScalarAction W Q small targetA targetB δ incl Vh Ih eA eB
          sheafify locallyBijective hG hQ action ∧
        ∀ (T : Scheme.{0}) (g : T ⟶ W),
          let T₀ := Over.mk g
          let fibre' := ShrinkHoms.functor (Q'.obj ⟨op T₀⟩) ⋙ inclFibre (F := Q₀') T g
          let fibre := ShrinkHoms.functor (Q.obj ⟨op T₀⟩) ⋙ inclFibre (F := Q₀) T g
          let inclₜ' := (incl'.app ⟨op T₀⟩).toFunctor
          let inclₜ := (incl.app ⟨op T₀⟩).toFunctor
          (∀ c : T₀ ⟶ C', ∃ z : Q'.obj ⟨op T₀⟩,
            Nonempty ((atlas'.φ.app ⟨op T⟩).toFunctor.obj (point c.left) ≅ fibre'.obj z) ∧
            Nonempty (QuotientObject.Trivialization J sourceA sourceB δ' T₀ (inclₜ'.obj z) (jB' T₀ c))) ∧
          (∀ c : T₀ ⟶ D, ∃ z : Q.obj ⟨op T₀⟩,
            Nonempty ((atlas.φ.app ⟨op T⟩).toFunctor.obj (point c.left) ≅ fibre.obj z) ∧
            Nonempty (QuotientObject.Trivialization J targetA targetB δ T₀ (inclₜ.obj z) (jB T₀ c)))) ∧
      presentation.V' = V' ∧ presentation.I' = I' ∧
      presentation.V = Vh ∧ presentation.I = Ih ∧
      presentation.A' = sourceA ∧ presentation.B' = sourceB ∧
      presentation.A = targetA ∧ presentation.B = targetB ∧
      HEq presentation.formsA' eA' ∧ HEq presentation.formsB' eB' ∧
      HEq presentation.formsA eA ∧ HEq presentation.formsB eB ∧
      HEq presentation.δ' δ' ∧ HEq presentation.δ δ ∧
      presentation.sourceCone = yoneda.obj C' ∧
      presentation.targetCone = yoneda.obj D ∧
      HEq presentation.sourceConeMap jB' ∧
      HEq presentation.targetConeMap jB := by
  exact h

theorem quotientPresentationCore_of_setup {W : Scheme.{0}} (setup' setup : ConeQuotientSetup W)
    (cmp : ConeQuotientComparison setup' setup)
    (atlas : ∀ S : ConeQuotientSetup W, ∃ a : Cones.EquivariantMorphism
      S.coneScaling.1 S.quotientAction, a.φ = S.atlasTrans)
    (triv : ∀ (S : ConeQuotientSetup W) (T : Scheme.{0}) (g : T ⟶ W) (c : Over.mk g ⟶ S.H),
    ∃ z : S.Q.obj ⟨op (Over.mk g)⟩,
      Nonempty ((S.atlasTrans.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c.left⟩⟩) ≅
        (S.fibFunctor (Over.mk g)).obj z) ∧
      Nonempty (QuotientObject.Trivialization (Scheme.fppfTopology.over W) S.A S.B S.δ
        (Over.mk g) ((S.incl.app ⟨op (Over.mk g)⟩).toFunctor.obj z) (S.jB (Over.mk g) c)))
    (lift : ∀ (S' S : ConeQuotientSetup W) (D : ConeQuotientComparison S' S),
      ∃ g : Cones.EquivariantMorphism S'.quotientAction S.quotientAction, g.φ = D.G_phi) :
    QuotientPresentationCore W setup'.H setup.H setup'.zero setup.zero setup'.scale setup.scale
      setup'.V setup'.I setup.V setup.I setup'.A setup'.B setup.A setup.B setup'.δ setup.δ
      setup'.eA setup'.eB setup.eA setup.eB setup'.jB setup.jB cmp.φ₀ cmp.φ₁ cmp.comm := by
  unfold QuotientPresentationCore
  intro J
  let sheafify := (SmoothAmbientConeQuotient.fppfOver_sheafify_and_locallyBijective W).1
  let locallyBijective :=
    (SmoothAmbientConeQuotient.fppfOver_sheafify_and_locallyBijective W).2
  let pres : SmoothAmbientConeQuotientPresentation W setup'.Q setup.Q :=
    { V' := setup'.V
      I' := setup'.I
      V := setup.V
      I := setup.I
      A' := setup'.A
      B' := setup'.B
      A := setup.A
      B := setup.B
      formsA' := setup'.eA
      formsB' := setup'.eB
      formsA := setup.eA
      formsB := setup.eB
      δ' := setup'.δ
      δ := setup.δ
      tangent := cmp.φ₀
      conormal := cmp.φ₁
      commutes := cmp.comm
      sourceCone := yoneda.obj setup'.H
      sourceConeMap := setup'.jB
      sourceIsConeQuotient := rfl
      targetCone := yoneda.obj setup.H
      targetConeMap := setup.jB
      targetIsConeQuotient := rfl
      sourceInclusion := eqToHom rfl ≫ setup'.incl
      sourceInclusionIsCanonical := rfl
      targetInclusion := eqToHom rfl ≫ setup.incl
      targetInclusionIsCanonical := rfl
      sheafify := sheafify
      locallyBijective := locallyBijective }
  refine ⟨setup'.Q, setup.Q, cmp.F, pres, cmp.F_isEquivalence, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · refine ⟨sheafify, locallyBijective, cmp.monoidalG, rfl, rfl, ?_⟩
    refine ⟨rfl, ?_⟩
    have hF : eqToHom (rfl : setup'.Q = setup'.Q).symm ≫ cmp.F ≫ eqToHom (rfl : setup.Q = setup.Q) =
        cmp.F := strongTrans_id_both cmp.F
    have hh := quotientPresentationTail_of_setup setup' setup cmp atlas triv lift _ hF
    exact hh
  all_goals exact HEq.rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Assemble the quotient presentations from the graded comparison, independently
of the origin of the conormal differentials and tangent bundles. -/
theorem quotientPresentationOfGradedComparison
    {B : Scheme.{0}} (P P' U U' : Over B)
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left]
    (atlas : ∀ S : ConeQuotientSetup U'.left, ∃ a : Cones.EquivariantMorphism
      S.coneScaling.1 S.quotientAction, a.φ = S.atlasTrans)
    (triv : ∀ (S : ConeQuotientSetup U'.left) (T : Scheme.{0}) (g : T ⟶ U'.left) (c : Over.mk g ⟶ S.H),
    ∃ z : S.Q.obj ⟨op (Over.mk g)⟩,
      Nonempty ((S.atlasTrans.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c.left⟩⟩) ≅
        (S.fibFunctor (Over.mk g)).obj z) ∧
      Nonempty (QuotientObject.Trivialization (Scheme.fppfTopology.over U'.left) S.A S.B S.δ
        (Over.mk g) ((S.incl.app ⟨op (Over.mk g)⟩).toFunctor.obj z) (S.jB (Over.mk g) c)))
    (lift : ∀ (S' S : ConeQuotientSetup U'.left) (D : ConeQuotientComparison S' S),
      ∃ g : Cones.EquivariantMorphism S'.quotientAction S.quotientAction, g.φ = D.G_phi)
    (V : U.left.Modules) (V' Vq : U'.left.Modules) :
    let C := (Over.mk i.left.normalConeToBase)
    let C' := (Over.mk i'.left.normalConeToBase)
    let D := (Over.pullback h.left).obj C
    ∀ (d : (Scheme.Hom.conormal i.left).obj ⟶ V) (d' : (Scheme.Hom.conormal i'.left).obj ⟶ V')
      (j : yoneda.obj C ⟶ LinearForms (Scheme.Hom.conormal i.left).obj (UnitModule U.left))
      (j' : yoneda.obj C' ⟶ LinearForms (Scheme.Hom.conormal i'.left).obj (UnitModule U'.left)),
    ∀ (hV : Scheme.Modules.isFiniteLocallyFree U.left V)
      (hV' : Scheme.Modules.isFiniteLocallyFree U'.left V')
      (hVq : Scheme.Modules.isFiniteLocallyFree U'.left Vq),
    let W : FiniteLocallyFreeSheaf U.left := ⟨V, hV⟩
    let W' : FiniteLocallyFreeSheaf U'.left := ⟨V', hV'⟩
    let Wq : FiniteLocallyFreeSheaf U'.left := ⟨Vq, hVq⟩
    let hb := Scheme.Modules.pullback h.left
    let I : Scheme.Modules _ := (Scheme.Hom.conormal i.left).obj
    let I' : Scheme.Modules _ := (Scheme.Hom.conormal i'.left).obj
    let Ih := hb.obj I
    let Vh := hb.obj V
    ∀ (f : Ih ⟶ I') (dq : Vh ⟶ V') (rq : V' ⟶ Vq),
    let K := DualTotal Wq
    let E' := DualTotal W'
    let E := (Over.pullback h.left).obj (DualTotal W)
    let baseChange := Over.mapPullbackAdj h.left
    let pointD := fun (T : Over U'.left) => (baseChange.homEquiv T C).symm
    let pointE := fun (T : Over U'.left) => (baseChange.homEquiv T (DualTotal W)).symm
    let one := Over.mk (𝟙 U'.left)
    let pointToBase := fun (T : Over U'.left) => (Over.mkIdTerminal (X := U'.left)).from T
    let transport := fun (T : Over U'.left) (M : U.left.Modules)
        (x : (PB ((Over.map h.left).obj T)).obj M ⟶
          (PB ((Over.map h.left).obj T)).obj (UnitModule U.left)) =>
      (Scheme.Modules.pullbackComp T.hom h.left).hom.app M ≫ x ≫
        (Scheme.Modules.pullbackComp T.hom h.left).inv.app (UnitModule U.left) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h.left).hom
    let eval := fun (T : Over U'.left) (b : T ⟶ D) =>
      transport T I (j.app (op ((Over.map h.left).obj T)) (pointD T b))
    let eval' := fun (T : Over U'.left) (c : T ⟶ C') =>
      show (PB T).obj (Scheme.Hom.conormal i'.left).obj ⟶ (PB T).obj (UnitModule U'.left) from
        j'.app (op T) c
    let tangent := fun (T : Over U'.left) (v : T ⟶ E) =>
      let T0 := (Over.map h.left).obj T
      transport T V (totalSpaceDualHomEquiv W T0 (pointE T v) ≫
        (Scheme.Modules.pullbackObjUnitIso T0.hom).inv)
    let tangent' := fun (T : Over U'.left) (v : T ⟶ E') =>
      totalSpaceDualHomEquiv W' T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    let relativeTangent := fun (T : Over U'.left) (v : T ⟶ K) =>
      totalSpaceDualHomEquiv Wq T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    let linear := fun (T : Over U'.left) (r : Γ(T.left, ⊤)) =>
      Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U'.left)) r
    let linePt := fun (T : Over U'.left) (r : Γ(T.left, ⊤)) =>
      (show T ⟶ RelativeLine U'.left from
        Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _))
    ∀ (act : DualTotal W ⨯ C ⟶ C) (act' : E' ⨯ C' ⟶ C')
      (actD : E ⨯ D ⟶ D) (α : C' ⟶ D)
      (κ : K ⟶ E') (u : E' ⟶ E)
      (zeroE : one ⟶ E) (zeroD : one ⟶ D) (zeroC' : one ⟶ C')
      (scaleC' : RelativeLine U'.left ⨯ C' ⟶ C')
      (scaleD : RelativeLine U'.left ⨯ D ⟶ D),
    ∀ (_actionLaws :
      f ≫ d' = hb.map d ≫ dq ∧
      IsNormalConeTangentAction i.left (HodgeAtoms.normalConeAmbientGluingIso i.left) j W d act ∧
      IsNormalConeTangentAction i'.left (HodgeAtoms.normalConeAmbientGluingIso i'.left) j' W' d' act' ∧
      (∀ (O : P.left.affineOpens) (O' : P'.left.affineOpens)
        (le : O'.1 ≤ q.left ⁻¹ᵁ O.1),
        let φ := (q.left.app O.1 ≫ P'.left.presheaf.map (homOfLE le).op).hom
        ∃ hφ : i.left.ker.ideal O ≤ (i'.left.ker.ideal O').comap φ,
        ∀ (T : Scheme.{0}) (c : T ⟶ C'.left)
          (χ : T ⟶ Spec (CommRingCat.of (i'.left.ker.ideal O').AssociatedGraded)),
          c ≫ (HodgeAtoms.normalConeAmbientGluingIso i'.left).hom.left ≫
            pullback.fst (GradedChart i'.left).toBase i'.left = χ ≫ (GradedChart i'.left).cover.f O' →
          c ≫ α.left ≫ pullback.fst C.hom h.left ≫
            (HodgeAtoms.normalConeAmbientGluingIso i.left).hom.left ≫
            pullback.fst (GradedChart i.left).toBase i.left =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i.left).cover.f O) ∧
      (∀ (T : Over U'.left) (v : T ⟶ E) (c : T ⟶ D),
        pointD T (Act actD v c) = Act act (pointE T v) (pointD T c)) ∧
      (∀ (T : Over U'.left) (v : T ⟶ E') (k : T ⟶ K) (c : T ⟶ C'),
        tangent T (v ≫ u) = (PB T).map dq ≫ tangent' T v ∧
        tangent' T (k ≫ κ) = (PB T).map rq ≫ relativeTangent T k ∧
        eval T (c ≫ α) = (PB T).map f ≫ eval' T c) ∧
      (∀ (T : Over U'.left) (v : T ⟶ E') (c : T ⟶ C'),
        Act act' v c ≫ α = Act actD (v ≫ u) (c ≫ α)) ∧
      Smooth u.left ∧ Surjective u.left ∧
      totalSpaceDualHomEquiv W ((Over.map h.left).obj one) (pointE one zeroE) = 0 ∧
      IsPullback κ (pointToBase K) u zeroE ∧
      Smooth α.left ∧ Surjective α.left ∧
      IsPullback
        (Act act' (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd)
        Limits.prod.snd α α ∧
      eval one zeroD = 0 ∧
      eval' one zeroC' = 0 ∧
      IsPullback (Act act' κ (pointToBase K ≫ zeroC')) (pointToBase K) α zeroD ∧
      (∀ (T : Over U'.left) (r : Γ(T.left, ⊤)) (c : T ⟶ C') (b : T ⟶ D),
        eval' T (Act scaleC' (linePt T r) c) =
          eval' T c ≫ linear T r ∧
        eval T (Act scaleD (linePt T r) b) =
          eval T b ≫ linear T r ∧
        Act scaleC' (linePt T r) c ≫ α = Act scaleD (linePt T r) (c ≫ α)) ∧
      (∀ (T : Over U'.left) (r : Γ(T.left, ⊤)) (k : T ⟶ K),
        let orbit := Act act' κ (pointToBase K ≫ zeroC')
        let kScaled := (totalSpaceDualHomEquiv Wq T).symm
          (totalSpaceDualHomEquiv Wq T k ≫
            Scheme.Modules.globalSectionsSmul (UnitModule T.left) r)
        kScaled ≫ orbit = Act scaleC' (linePt T r) (k ≫ orbit))),
    let J := Scheme.fppfTopology.over U'.left
    let O := UnitModule U'.left
    ∀ (sourceA sourceB targetA targetB AK : Sheaf J AddCommGrpCat.{0})
      (eA' : sourceA.obj ⋙ forget AddCommGrpCat ≅ LinearForms V' O)
      (eB' : sourceB.obj ⋙ forget AddCommGrpCat ≅ LinearForms I' O)
      (eA : targetA.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vh O)
      (eB : targetB.obj ⋙ forget AddCommGrpCat ≅ LinearForms Ih O)
      (eK : AK.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vq O),
    ∀ (_additiveLaws :
      LinearFormsModelAdditive eA' ∧ LinearFormsModelAdditive eB' ∧
      LinearFormsModelAdditive eA ∧ LinearFormsModelAdditive eB ∧
      LinearFormsModelAdditive eK),
    ∀ (δ' : sourceA ⟶ sourceB) (δ : targetA ⟶ targetB) (φ₀ : sourceA ⟶ targetA) (φ₁ : sourceB ⟶ targetB) (ν : AK ⟶ sourceA)
      (comm : δ' ≫ φ₁ = φ₀ ≫ δ) (zero : ν ≫ φ₀ = 0),
    ∀ (_dualLaws :
      (ShortComplex.mk ν φ₀ zero).ShortExact ∧
      IsDualLinearFormsMap dq eA' eA φ₀ ∧
      IsDualLinearFormsMap rq eK eA' ν ∧
      IsDualLinearFormsMap f eB' eB φ₁ ∧
      IsDualLinearFormsMap d' eA' eB' δ' ∧
      IsDualLinearFormsMap (hb.map d) eA eB δ),
    QuotientPresentationCore U'.left C' D zeroC' zeroD scaleC' scaleD V' I' Vh Ih
      sourceA sourceB targetA targetB δ' δ eA' eB' eA eB
      (fun T c => eB'.inv.app (op T) (eval' T c)) (fun T c => eB.inv.app (op T) (eval T c))
      φ₀ φ₁ comm := by
  intro C C' D d d' j j' hV hV' hVq
    W W' Wq hb I I' Ih Vh f dq rq K E' E baseChange pointD pointE
    one pointToBase transport eval eval' tangent tangent' relativeTangent linear linePt
    act act' actD α κ u zeroE zeroD zeroC' scaleC' scaleD actionLaws
    J O
    sourceA sourceB targetA targetB AK eA' eB' eA eB eK additiveLaws
    δ' δ φ₀ φ₁ ν comm zero dualLaws
  rcases actionLaws with
    ⟨hfd, hLaw, hLaw', hCharts, hActD, hMapCompat, hActα, hSmoothU, hSurjU, hZeroE, hPbκ,
      hSmoothα, hSurjα, hPbActα, hZeroD, hZeroC', hPbOrbit, hScale, hOrbitScale⟩
  rcases additiveLaws with ⟨hAddA', hAddB', hAddA, hAddB, hAddK⟩
  rcases dualLaws with ⟨hExact, hDualφ₀, hDualν, hDualφ₁, hDualδ', hDualδ⟩
  have hLawCopy := hLaw
  have hLaw'Copy := hLaw'
  rcases hLawCopy with ⟨_, _, _, _, _, _, _, _, _, _, hMonoJ, hActJ, _, _⟩
  rcases hLaw'Copy with ⟨_, _, _, _, _, _, _, _, _, _, hMonoJ', hActJ', _, _⟩
  have : Mono j := hMonoJ
  have : Mono j' := hMonoJ'
  let evalDNat : yoneda.obj D ⟶ LinearForms Ih O :=
    (SmoothAmbientConeQuotient.overPullbackYonedaIso h.left C).hom ≫
      Functor.whiskerLeft (Over.map h.left).op j ≫
      (SmoothAmbientConeQuotient.pullbackLinearFormsTransportIso h.left I).hom
  have hMonoEvalD : Mono evalDNat := by
    have : Mono (Functor.whiskerLeft (Over.map h.left).op j) :=
      SmoothAmbientConeQuotient.mono_whiskerLeft_of_mono (Over.map h.left).op j
    dsimp only [evalDNat]
    infer_instance
  let tangentENat : yoneda.obj E ≅ LinearForms Vh O :=
    SmoothAmbientConeQuotient.overPullbackYonedaIso h.left (DualTotal W) ≪≫
      Functor.isoWhiskerLeft (Over.map h.left).op
        (SmoothAmbientConeQuotient.dualTotalTangentIso W) ≪≫
      SmoothAmbientConeQuotient.pullbackLinearFormsTransportIso h.left V
  let tangent'Nat : yoneda.obj E' ≅ LinearForms V' O :=
    SmoothAmbientConeQuotient.dualTotalTangentIso W'
  let relTangentNat : yoneda.obj K ≅ LinearForms Vq O :=
    SmoothAmbientConeQuotient.dualTotalTangentIso Wq
  have hAffineE' : IsAffineHom E'.hom := ((totalSpaceScheme U'.left).obj W'.dual).prop
  have hSmoothE' : Smooth E'.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme W'.dual
  have hAffineDualW : IsAffineHom (DualTotal W).hom :=
    ((totalSpaceScheme U.left).obj W.dual).prop
  have hSmoothDualW : Smooth (DualTotal W).hom :=
    SmoothAmbientConeQuotient.smooth_totalSpaceScheme W.dual
  have hAffineE : IsAffineHom E.hom :=
    MorphismProperty.pullback_snd (DualTotal W).hom h.left hAffineDualW
  have hSmoothE : Smooth E.hom :=
    MorphismProperty.pullback_snd (DualTotal W).hom h.left hSmoothDualW
  let setup' : SmoothAmbientConeQuotient.ConeQuotientSetup U'.left :=
    { V := V'
      I := I'
      d := d'
      A := sourceA
      B := sourceB
      eA := eA'
      eB := eB'
      addA := hAddA'
      addB := hAddB'
      δ := δ'
      dual_δ := hDualδ'
      H := C'
      E := E'
      isAffineE := hAffineE'
      isSmoothE := hSmoothE'
      eval := j'
      mono_eval := hMonoJ'
      tangent := tangent'Nat
      act := act'
      act_eval := fun T v c => by
        have h := hActJ' T v c
        dsimp only at h
        rw [Iso.hom_inv_id_app_apply] at h
        exact h
      zero := zeroC'
      zero_eval := hZeroC'
      scale := scaleC'
      scale_eval := fun T r c => (hScale T r c (pointToBase T ≫ zeroD)).1 }
  let setup : SmoothAmbientConeQuotient.ConeQuotientSetup U'.left :=
    { V := Vh
      I := Ih
      d := hb.map d
      A := targetA
      B := targetB
      eA := eA
      eB := eB
      addA := hAddA
      addB := hAddB
      δ := δ
      dual_δ := hDualδ
      H := D
      E := E
      isAffineE := hAffineE
      isSmoothE := hSmoothE
      eval := evalDNat
      mono_eval := hMonoEvalD
      tangent := tangentENat
      act := actD
      act_eval := fun T v c => by
        let T0 := (Over.map h.left).obj T
        have h1 := hActJ T0 (pointE T v) (pointD T c)
        dsimp only at h1
        rw [Iso.hom_inv_id_app_apply] at h1
        change transport T I (j.app (op T0) (pointD T (Act actD v c))) =
          ((PB T).map (hb.map d) ≫ tangent T v) +
            (show (PB T).obj Ih ⟶ (PB T).obj O from transport T I (j.app (op T0) (pointD T c)))
        rw [hActD T v c, h1]
        dsimp only [transport, tangent, T0]
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        congr 1
        have hnat := (Scheme.Modules.pullbackComp T.hom h.left).hom.naturality d
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
        exact (reassoc_of% hnat.symm) _
      zero := zeroD
      zero_eval := hZeroD
      scale := scaleD
      scale_eval := fun T r b => (hScale T r (pointToBase T ≫ zeroC') b).2.1 }
  let cmp : SmoothAmbientConeQuotient.ConeQuotientComparison setup' setup :=
    { Vq := Vq
      dq := dq
      rq := rq
      f := f
      AK := AK
      eK := eK
      addK := hAddK
      K := K
      relativeTangent := relTangentNat
      κ := κ
      u := u
      α := α
      zeroE := zeroE
      φ₀ := φ₀
      φ₁ := φ₁
      ν := ν
      comm := comm
      zero := zero
      dual_φ₀ := hDualφ₀
      dual_ν := hDualν
      dual_φ₁ := hDualφ₁
      tangent_u := fun T v =>
        (hMapCompat T v (pointToBase T ≫ relTangentNat.inv.app (op one) (0 : (PB one).obj Vq ⟶ (PB one).obj O))
          (pointToBase T ≫ zeroC')).1
      tangent_κ := fun T k =>
        (hMapCompat T (pointToBase T ≫ tangent'Nat.inv.app (op one) (0 : (PB one).obj V' ⟶ (PB one).obj O)) k
          (pointToBase T ≫ zeroC')).2.1
      eval_α := fun T c =>
        (hMapCompat T (pointToBase T ≫ tangent'Nat.inv.app (op one) (0 : (PB one).obj V' ⟶ (PB one).obj O))
          (pointToBase T ≫ relTangentNat.inv.app (op one) (0 : (PB one).obj Vq ⟶ (PB one).obj O)) c).2.2
      act_α := hActα
      smooth_u := hSmoothU
      surj_u := hSurjU
      zeroE_tangent := by
        change transport one V
            (totalSpaceDualHomEquiv W ((Over.map h.left).obj one) (pointE one zeroE) ≫
              (Scheme.Modules.pullbackObjUnitIso ((Over.map h.left).obj one).hom).inv) = 0
        rw [hZeroE]
        simp [transport]
      pb_κ := hPbκ
      smooth_α := hSmoothα
      surj_α := hSurjα
      pb_act_α := hPbActα
      scale_α := fun T r c => (hScale T r c (pointToBase T ≫ zeroD)).2.2 }
  exact quotientPresentationCore_of_setup setup' setup cmp atlas triv lift

end HodgeAtoms.Stack

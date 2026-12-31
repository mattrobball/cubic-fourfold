module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_chart_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.conormal_differential
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.quotient_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.tangent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotientSpecs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.chosen_conormal_differential_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.basic_setup
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Abstract extraction of a smooth-chart conormal differential model satisfying
`IsSmoothChartConormalDifferential` from a chart-model Sigma equality over a fixed
derived-category localization `loc`. -/
@[blueprint "HodgeAtoms.Stack.chartCotangentModel_of_eq"]
theorem chartCotangentModel_of_eq
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) t)
    (hp : IsRepresentableWith (fun _ _ _ => True) t)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {loc : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))}
    (j : U ⟶ P) [closed : IsClosedImmersion j]
    {V : U.Modules}
    {d : (@Scheme.Hom.conormal _ _ j (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶ V}
    (hΩ : ∃ Ω : P.Modules, Scheme.Modules.isFiniteLocallyFree P Ω ∧
      Nonempty (uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((@DerivedCategory.homologyFunctor _ _ _ loc (0 : ℤ)).obj
          ((@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S t hP hS
            (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S)
              (f := t) hP hS a) loc)))))
    (heq : (⟨V, d⟩ : Σ M : U.Modules, (@Scheme.Hom.conormal _ _ j
      (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶ M) =
      ⟨(Scheme.Modules.pullback j).obj hΩ.choose,
        (@conormalDifferentialOnSmoothCharts S hS P U t hP hsm hp a loc j closed hΩ.choose
          (Classical.choice hΩ.choose_spec.2)).choose⟩) :
    ∃ (Ω : P.Modules) (_ : Scheme.Modules.isFiniteLocallyFree P Ω)
      (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((@DerivedCategory.homologyFunctor _ _ _ loc (0 : ℤ)).obj
          ((@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S t hP hS
            (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S)
              (f := t) hP hS a) loc))))
      (d₀ : (@Scheme.Hom.conormal _ _ j (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶
        (Scheme.Modules.pullback j).obj Ω),
      @IsSmoothChartConormalDifferential S hS P U t hP a loc j closed Ω model d₀ ∧
      ∃ u : V ≅ (Scheme.Modules.pullback j).obj Ω, d ≫ u.hom = d₀ := by
  refine ⟨hΩ.choose, hΩ.choose_spec.1, Classical.choice hΩ.choose_spec.2,
    (@conormalDifferentialOnSmoothCharts S hS P U t hP hsm hp a loc j closed hΩ.choose
      (Classical.choice hΩ.choose_spec.2)).choose,
    @chosenConormalDifferential_law S hS P U t hP hsm hp a loc j closed hΩ.choose
      (Classical.choice hΩ.choose_spec.2), ?_⟩
  cases heq
  exact ⟨Iso.refl _, Category.comp_id _⟩

/-- Every chart cotangent differential comes from a finite locally free degree-zero cotangent
model on the ambient scheme satisfying the smooth-chart conormal compatibility law, identified
with the given pair via an isomorphism of `𝒪_U`-modules. -/
@[blueprint "HodgeAtoms.Stack.isChartCotangentDifferential_exists_law"]
theorem isChartCotangentDifferential_exists_law
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p)
    (V : c.U.Modules)
    (d : (@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj ⟶ V)
    (h : IsChartCotangentDifferential hS a c V d) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
    let R := ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
    letI := derivedSheafLocallySmall.{1} R
    letI loc : HasDerivedCategory.{1} (SheafOfModules.{1} R) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))
    ∃ (Ω : c.P.Modules) (_ : Scheme.Modules.isFiniteLocallyFree c.P Ω)
      (model : uliftModulePresheaf.{1} c.P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf c.P ((@DerivedCategory.homologyFunctor _ _ _ loc (0 : ℤ)).obj
          ((@RelativeDmCotangentPresentation.cotangentObject (schemeStack c.P) S c.toTarget hP hS
            (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack c.P) (S := S)
              (f := c.toTarget) hP hS a) loc))))
      (d₀ : (@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj ⟶
        (Scheme.Modules.pullback c.i).obj Ω),
      @IsSmoothChartConormalDifferential S hS c.P c.U c.toTarget hP a loc c.i c.isClosedImmersion Ω model d₀ ∧
      ∃ u : V ≅ (Scheme.Modules.pullback c.i).obj Ω, d ≫ u.hom = d₀ := by
  exact @chartCotangentModel_of_eq S hS c.P c.U c.toTarget
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)) c.smooth
    (hS.diagonal c.P c.toTarget) a _ c.i c.isClosedImmersion V d _ h.eq_model

/-- Two chart cotangent differentials on the same closed embedding `U ↪ P` whose ambient
smooth maps differ by composition with a representable étale morphism `i : S' ⟶ S` are
intertwined by an isomorphism of their target `𝒪_U`-modules. -/
@[blueprint "HodgeAtoms.Stack.isChartCotangentDifferential_iso_of_etaleBase"]
theorem isChartCotangentDifferential_iso_of_etaleBase
    {X S S' : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {p' : StackInGroupoids.Hom X S'}
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)
    (i : StackInGroupoids.Hom S' S)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) i)
    {U P : Scheme.{0}}
    {toSource : StackInGroupoids.Hom (schemeStack U) X}
    {etaleU : IsRepresentableWith (HoldsViaSome @Etale) toSource}
    {toTarget : StackInGroupoids.Hom (schemeStack P) S}
    {toTarget' : StackInGroupoids.Hom (schemeStack P) S'}
    {smooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget}
    {smooth' : IsRepresentableWith (HoldsViaSome @Smooth) toTarget'}
    (hTarget : @Eq ((schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      toTarget (Pseudofunctor.StrongTrans.vcomp toTarget' i))
    {j : U ⟶ P} {closed : IsClosedImmersion j}
    {over : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j) ≫ toTarget :
      (schemeStack U).toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ toSource ≫ p}
    {over' : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j) ≫ toTarget' :
      (schemeStack U).toSchPseudofunctor ⟶ S'.toSchPseudofunctor) ≅ toSource ≫ p'}
    {V V' : U.Modules}
    {d : (@Scheme.Hom.conormal _ _ j (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶ V}
    {d' : (@Scheme.Hom.conormal _ _ j (@IsImmersion.instOfIsClosedImmersion _ _ _ closed)).obj ⟶ V'}
    (h : IsChartCotangentDifferential hS a
      (⟨U, toSource, etaleU, P, toTarget, smooth, j, closed, over⟩ :
        RelativeConeEmbeddingChart p) V d)
    (h' : IsChartCotangentDifferential hS' a'
      (⟨U, toSource, etaleU, P, toTarget', smooth', j, closed, over'⟩ :
        RelativeConeEmbeddingChart p') V' d') :
    ∃ ψ : V ≅ V', d ≫ ψ.hom = d' := by
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
  let R := ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
  letI := derivedSheafLocallySmall.{1} R
  letI loc : HasDerivedCategory.{1} (SheafOfModules.{1} R) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))
  obtain ⟨Ω, hΩfin, model, d₀, hdLaw, u, hu⟩ :=
    isChartCotangentDifferential_exists_law hS a
      (⟨U, toSource, etaleU, P, toTarget, smooth, j, closed, over⟩ :
        RelativeConeEmbeddingChart p) V d h
  obtain ⟨Ω', hΩ'fin, model', d₀', hd'Law, u', hu'⟩ :=
    isChartCotangentDifferential_exists_law hS' a'
      (⟨U, toSource, etaleU, P, toTarget', smooth', j, closed, over'⟩ :
        RelativeConeEmbeddingChart p') V' d' h'
  have cmu : ((schemeStackMap (𝟙 P) :
        StackInGroupoids.Hom (schemeStack P) (schemeStack P)) ≫
      toTarget : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅
      (toTarget' : (schemeStack P).toSchPseudofunctor ⟶ S'.toSchPseudofunctor) ≫
        (i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (coneSchemeMapId P) toTarget ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) toTarget ≪≫ eqToIso hTarget
  obtain ⟨phi, hphi⟩ := @conormalDifferential_etaleBase S S' P U hS hS' hP toTarget toTarget' i cmu
    etale smooth smooth' a a' _ j closed Ω Ω' hΩfin hΩ'fin model model' d₀ d₀' hdLaw hd'Law
  refine ⟨u ≪≫ (Scheme.Modules.pullback j).mapIso phi ≪≫ u'.symm, ?_⟩
  have h1 : d ≫ (u ≪≫ (Scheme.Modules.pullback j).mapIso phi ≪≫ u'.symm).hom =
      ((d ≫ u.hom) ≫ (Scheme.Modules.pullback j).map phi.hom) ≫ u'.inv :=
    (Category.assoc d u.hom _).symm.trans (Category.assoc (d ≫ u.hom) _ u'.inv).symm
  have h2 : ((d ≫ u.hom) ≫ (Scheme.Modules.pullback j).map phi.hom) ≫ u'.inv =
      (d₀ ≫ (Scheme.Modules.pullback j).map phi.hom) ≫ u'.inv :=
    congrArg (fun f => (f ≫ (Scheme.Modules.pullback j).map phi.hom) ≫ u'.inv) hu
  have h3 : (d₀ ≫ (Scheme.Modules.pullback j).map phi.hom) ≫ u'.inv = d₀' ≫ u'.inv :=
    congrArg (· ≫ u'.inv) hphi
  have h4 : d₀' ≫ u'.inv = d' :=
    (congrArg (· ≫ u'.inv) hu'.symm).trans
      ((Category.assoc d' u'.hom u'.inv).trans
        ((congrArg (d' ≫ ·) u'.hom_inv_id).trans (Category.comp_id d')))
  exact h1.trans (h2.trans (h3.trans h4))

/-- An isomorphism between the tangent-dual modules of two relative cone chart quotient
presentations on the same closed embedding, intertwining their conormal differentials, induces
an equivalence of their quotient total categories over the chart base scheme. -/
@[blueprint "HodgeAtoms.Stack.quotientEquiv_of_differentialIso"]
theorem quotientEquiv_of_differentialIso
    {X S S' : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {p' : StackInGroupoids.Hom X S'}
    {U P : Scheme.{0}}
    {toSource : StackInGroupoids.Hom (schemeStack U) X}
    {etaleU : IsRepresentableWith (HoldsViaSome @Etale) toSource}
    {toTarget : StackInGroupoids.Hom (schemeStack P) S}
    {toTarget' : StackInGroupoids.Hom (schemeStack P) S'}
    {smooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget}
    {smooth' : IsRepresentableWith (HoldsViaSome @Smooth) toTarget'}
    {j : U ⟶ P} {closed : IsClosedImmersion j}
    {over : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j) ≫ toTarget :
      (schemeStack U).toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ toSource ≫ p}
    {over' : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j) ≫ toTarget' :
      (schemeStack U).toSchPseudofunctor ⟶ S'.toSchPseudofunctor) ≅ toSource ≫ p'}
    (Pr : RelativeConeChartQuotientPresentation
      (⟨U, toSource, etaleU, P, toTarget, smooth, j, closed, over⟩ :
        RelativeConeEmbeddingChart p))
    (Pr' : RelativeConeChartQuotientPresentation
      (⟨U, toSource, etaleU, P, toTarget', smooth', j, closed, over'⟩ :
        RelativeConeEmbeddingChart p'))
    (psi : Pr.tangentDual.obj ≅ Pr'.tangentDual.obj)
    (hpsi : Pr.differential ≫ psi.hom = Pr'.differential) :
    ∃ E : Pr.quotient.CoGrothendieck ≌ Pr'.quotient.CoGrothendieck,
      Nonempty (E.functor ⋙ Pseudofunctor.CoGrothendieck.forget Pr'.quotient ≅
        Pseudofunctor.CoGrothendieck.forget Pr.quotient) := by
  have : AlgebraicGeometry.IsClosedImmersion j := closed
  have : AlgebraicGeometry.IsImmersion j :=
    @AlgebraicGeometry.IsImmersion.instOfIsClosedImmersion _ _ _ closed
  let J := Scheme.fppfTopology.over U
  let F := linearFunctionalsPresheaf U
  let conQ : QuasicoherentSheaf U := ⟨_, Pr.conormalQuasicoherent⟩
  let A : Sheaf J AddCommGrpCat.{0} := ⟨F.obj (op Pr.tangentDual), Pr.tangentSheaf⟩
  let A' : Sheaf J AddCommGrpCat.{0} := ⟨F.obj (op Pr'.tangentDual), Pr'.tangentSheaf⟩
  let Bsh : Sheaf J AddCommGrpCat.{0} := ⟨F.obj (op conQ), Pr.conormalSheafCondition⟩
  let dQ : conQ ⟶ Pr.tangentDual := ⟨Pr.differential⟩
  let dQ' : conQ ⟶ Pr'.tangentDual := ⟨Pr'.differential⟩
  let dSh : A ⟶ Bsh := ⟨F.map (Quiver.Hom.op dQ)⟩
  let dSh' : A' ⟶ Bsh := ⟨F.map (Quiver.Hom.op dQ')⟩
  let H := yoneda.obj (Over.mk j.normalConeToBase)
  let jcone : ∀ T : Over U, H.obj (op T) → Bsh.obj.obj (op T) :=
    fun T z => relativeSpecSymmetricAlgebraHomAddEquiv j.conormal T
      (z ≫ (MorphismProperty.Over.forget @IsAffineHom ⊤ U).map
        j.normalConeToNormalSheafOver)
  let psiQ : Pr.tangentDual ≅ Pr'.tangentDual :=
    { hom := ⟨psi.hom⟩
      inv := ⟨psi.inv⟩
      hom_inv_id := congrArg InducedCategory.Hom.mk psi.hom_inv_id
      inv_hom_id := congrArg InducedCategory.Hom.mk psi.inv_hom_id }
  let φ0 : A' ≅ A :=
    (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{0}).preimageIso (F.mapIso psiQ.op)
  have hφ0hom : φ0.hom.hom = F.map (Quiver.Hom.op psiQ.hom) := by
    change (sheafToPresheaf J AddCommGrpCat.{0}).map φ0.hom =
      F.map (Quiver.Hom.op psiQ.hom)
    dsimp only [φ0]
    rw [Functor.FullyFaithful.preimageIso_hom]
    exact (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{0}).map_preimage _
  have hcomm : dSh' = φ0.hom ≫ dSh := by
    apply Sheaf.hom_ext
    have hdQ : dQ ≫ psiQ.hom = dQ' := congrArg InducedCategory.Hom.mk hpsi
    have hop : Quiver.Hom.op dQ' = Quiver.Hom.op psiQ.hom ≫ Quiver.Hom.op dQ :=
      (congrArg Quiver.Hom.op hdQ).symm.trans (op_comp (f := dQ) (g := psiQ.hom))
    have h1 : F.map (Quiver.Hom.op dQ') =
        F.map (Quiver.Hom.op psiQ.hom) ≫ F.map (Quiver.Hom.op dQ) :=
      (congrArg F.map hop).trans (F.map_comp _ _)
    exact h1.trans (congrArg (· ≫ F.map (Quiver.Hom.op dQ)) hφ0hom.symm)
  have : ∀ T : Over U,
      HasWeakSheafify ((Scheme.fppfTopology.over U).over T) (Type 0) :=
    (SmoothAmbientConeQuotient.fppfOver_sheafify_and_locallyBijective U).1
  have : ∀ T : Over U,
      ((Scheme.fppfTopology.over U).over T).WEqualsLocallyBijective (Type 0) :=
    (SmoothAmbientConeQuotient.fppfOver_sheafify_and_locallyBijective U).2
  obtain ⟨eta, heta⟩ := normalConeQuotientSubstack_equiv_of_arrowIso
    (J := J) (A := A) (A' := A') (B := Bsh) (d := dSh) (d' := dSh') φ0 hcomm H jcone
  have hPr : Pr.quotient = normalConeQuotientSubstack J A Bsh dSh H jcone :=
    Pr.quotient_eq_normalConeQuotientSubstack
  have hPr' : Pr'.quotient = normalConeQuotientSubstack J A' Bsh dSh' H jcone :=
    Pr'.quotient_eq_normalConeQuotientSubstack
  rw [hPr, hPr']
  have : (Pseudofunctor.CoGrothendieck.map eta).IsEquivalence :=
    coGrothendieckMap_isEquivalence eta heta
  let E0 : (Pseudofunctor.CoGrothendieck
        (normalConeQuotientSubstack J A' Bsh dSh' H jcone)) ≌
      (Pseudofunctor.CoGrothendieck
        (normalConeQuotientSubstack J A Bsh dSh H jcone)) :=
    (Pseudofunctor.CoGrothendieck.map eta).asEquivalence
  let E : (Pseudofunctor.CoGrothendieck
        (normalConeQuotientSubstack J A Bsh dSh H jcone)) ≌
      (Pseudofunctor.CoGrothendieck
        (normalConeQuotientSubstack J A' Bsh dSh' H jcone)) :=
    E0.symm
  refine ⟨E, ?_⟩
  refine ⟨?_⟩
  have hcomp : (E0.inverse ⋙ Pseudofunctor.CoGrothendieck.map eta) ⋙
      Pseudofunctor.CoGrothendieck.forget
        (normalConeQuotientSubstack J A Bsh dSh H jcone) =
      E0.inverse ⋙ Pseudofunctor.CoGrothendieck.forget
        (normalConeQuotientSubstack J A' Bsh dSh' H jcone) := by
    rw [Functor.assoc, Pseudofunctor.CoGrothendieck.map_comp_forget eta]
  exact (eqToIso hcomp.symm).trans
    (Functor.isoWhiskerRight E0.counitIso
      (Pseudofunctor.CoGrothendieck.forget
        (normalConeQuotientSubstack J A Bsh dSh H jcone)))

/-- Replacing the relative base by a representable étale base change gives an equivalence
of the chosen relative cone chart quotients over the chart base scheme. -/
@[blueprint "HodgeAtoms.Stack.chosenQuotient_etaleBase"]
theorem chosenQuotient_etaleBase
    {S : Scheme.{0}} {X B B' : StackOver S}
    (hB : IsAlgebraicStack B.X) (hB' : IsAlgebraicStack B'.X)
    (p : StackInGroupoids.Hom X.X B.X) (p' : StackInGroupoids.Hom X.X B'.X)
    (i : StackInGroupoids.Hom B'.X B.X)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) i)
    (a : SmoothAtlas B.X.toSchPseudofunctor)
    (a' : SmoothAtlas B'.X.toSchPseudofunctor)
    (W' : RelativeConeEmbeddingChart p')
    (toTarget : StackInGroupoids.Hom (schemeStack W'.P) B.X)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget)
    (overTarget : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map W'.i) ≫ toTarget :
      (schemeStack W'.U).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      W'.toSource ≫ p)
    (hTarget : @Eq ((schemeStack W'.P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      toTarget (Pseudofunctor.StrongTrans.vcomp W'.toTarget i)) :
    let W : RelativeConeEmbeddingChart p :=
      { U := W'.U, toSource := W'.toSource, etale := W'.etale, P := W'.P,
        toTarget := toTarget, smooth := smooth, i := W'.i,
        isClosedImmersion := W'.isClosedImmersion, overTarget := overTarget }
    ∃ E : (chosenRelativeConeChartQuotient hB a W).CoGrothendieck ≌
        (chosenRelativeConeChartQuotient hB' a' W').CoGrothendieck,
      Nonempty (E.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (chosenRelativeConeChartQuotient hB' a' W') ≅
        Pseudofunctor.CoGrothendieck.forget
          (chosenRelativeConeChartQuotient hB a W)) := by
  cases W' with
  | mk U toSource etaleU P toTarget' smooth' j closed over' =>
    dsimp only at toTarget smooth overTarget hTarget ⊢
    let W : RelativeConeEmbeddingChart p :=
      ⟨U, toSource, etaleU, P, toTarget, smooth, j, closed, overTarget⟩
    let W' : RelativeConeEmbeddingChart p' :=
      ⟨U, toSource, etaleU, P, toTarget', smooth', j, closed, over'⟩
    let Pr := chosenRelativeConeChartQuotientPresentation hB a W
    let Pr' := chosenRelativeConeChartQuotientPresentation hB' a' W'
    obtain ⟨psi, hpsi⟩ :=
      isChartCotangentDifferential_iso_of_etaleBase
        Pr.algebraicBase Pr'.algebraicBase Pr.smoothAtlas Pr'.smoothAtlas
        i etale hTarget Pr.cotangentModel Pr'.cotangentModel
    change ∃ E : (chosenRelativeConeChartQuotient hB a W).CoGrothendieck ≌
        (chosenRelativeConeChartQuotient hB' a' W').CoGrothendieck,
      Nonempty (E.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (chosenRelativeConeChartQuotient hB' a' W') ≅
        Pseudofunctor.CoGrothendieck.forget
          (chosenRelativeConeChartQuotient hB a W))
    rw [← (chosenRelativeConeChartQuotientPresentation_spec hB a W).2.2,
        ← (chosenRelativeConeChartQuotientPresentation_spec hB' a' W').2.2]
    exact quotientEquiv_of_differentialIso Pr Pr' psi hpsi

end HodgeAtoms.Stack

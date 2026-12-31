module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography.api
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_isStack
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.abelian_quotient_trivial_torsor_chart
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_part.total_model
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_part.lift

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The quotient-chart part of a Behrend--Fantechi cone witness, over a general
Deligne--Mumford stack `X` over a scheme `S`, from modules `M₀, M₁`, a map
`δ : M₀ ⟶ M₁` between their carriers and a total-space package `V₁` for `M₁`:
the ambient total stack of the abelian quotient `[A₁/A₀]`, the bundle stack
`V₁.total` over `S`, the quotient map, and the trivial-torsor chart data and
compatibilities. This is the part of `BehrendFantechiConeWitness` that does
not involve the cone or the slice presentation. -/
structure BehrendFantechiQuotientPart {S : Scheme.{0}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r₁ : ℕ}
    (M₀ M₁ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁) : Type 2 where
  ambient : StackOver S
  ambientProj : StackInGroupoids.Hom ambient.X X.X
  bundle : StackOver S
  quotient : StackOver.Hom bundle ambient
  projection : StackOver.Hom bundle X
  bundleEq : bundle = ⟨V₁.total, V₁.proj.vcomp X.toBase⟩
  projectionEq : bundleEq ▸ projection =
    (Over.homMk V₁.proj rfl : StackOver.Hom ⟨V₁.total, V₁.proj.vcomp X.toBase⟩ X)
  quotientChartMap :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let Q := abelianQuotientStack J A₀ A₁ dAb
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    sections ⟶ Q
  quotientTrivialization :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    ∀ (U : X.X.toSchPseudofunctor.CoGrothendieck) (b : sections.obj ⟨op U⟩),
      QuotientObject.Trivialization J A₀ A₁ dAb U
        ((quotientChartMap.app ⟨op U⟩).toFunctor.obj b)
        (pt F (show ULift.{1}
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).obj ⟨op U⟩) from b).down)
  quotientRestriction :
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    ∀ {U V : X.X.toSchPseudofunctor.CoGrothendieck}
      (g : V ⟶ U)
      (b : sections.obj ⟨op U⟩) (W : (Over V)ᵒᵖ),
        ((quotientChartMap.naturality g.op.toLoc).hom.toNatTrans.app b).toIso.hom.hom.hom.app W
          ((quotientTrivialization V ((sections.map g.op.toLoc).toFunctor.obj b)).iso.hom.hom.hom.app W
            (abelianSheafToGrpSheafObjEquiv (A₀.over V) W 1)) =
        (quotientTrivialization U b).iso.hom.hom.hom.app (op ((Over.map g).obj W.unop))
          (abelianSheafToGrpSheafObjEquiv (A₀.over U) (op ((Over.map g).obj W.unop)) 1)
  quotientChartEquiv :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let Q := abelianQuotientStack J A₀ A₁ dAb
    ambient.X.toSchPseudofunctor.CoGrothendieck ≌ Q.CoGrothendieck
  quotientChartSections :
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₁ := forgetMod.obj M₁.carrier
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    V₁.total.toSchPseudofunctor.CoGrothendieck ⥤ sections.CoGrothendieck
  quotientHeQ :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let Q := abelianQuotientStack J A₀ A₁ dAb
    quotientChartEquiv.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q ≅
      Pseudofunctor.CoGrothendieck.map ambientProj
  quotientSectionProjection :
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₁ := forgetMod.obj M₁.carrier
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    quotientChartSections ⋙ Pseudofunctor.CoGrothendieck.forget sections =
      Pseudofunctor.CoGrothendieck.map V₁.proj
  quotientTriangle :
    let qMap : StackInGroupoids.Hom V₁.total ambient.X := (bundleEq ▸ quotient).left
    (qMap ≫ ambientProj : V₁.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ V₁.proj
  quotientCommutation :
    let qMap : StackInGroupoids.Hom V₁.total ambient.X := (bundleEq ▸ quotient).left
    Pseudofunctor.CoGrothendieck.map qMap ⋙ quotientChartEquiv.functor ≅
      quotientChartSections ⋙ Pseudofunctor.CoGrothendieck.map quotientChartMap
  quotientUniversalSection :
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₁ := forgetMod.obj M₁.carrier
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    ∀ y, HEq (pt F (show ULift.{1}
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).obj
          ⟨op (quotientChartSections.obj y).base⟩)
        from (quotientChartSections.obj y).fiber).down)
      (V₁.universal.1 (op y))
  quotientCommutationLaw :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let Q := abelianQuotientStack J A₀ A₁ dAb
    let qMap : StackInGroupoids.Hom V₁.total ambient.X := (bundleEq ▸ quotient).left
    ∀ y, (Pseudofunctor.CoGrothendieck.forget Q).map (quotientCommutation.hom.app y) ≫
        eqToHom (Functor.congr_obj quotientSectionProjection y) =
      quotientHeQ.hom.app ((Pseudofunctor.CoGrothendieck.map qMap).obj y) ≫
        (totalModificationComponent quotientTriangle y).hom

/-- The section presheaf of a module carrier, identified with the underlying
presheaf of the corresponding abelian sheaf on the big site. -/
private noncomputable def quotientPartSectionsIso {S : Scheme.{0}} (X : StackOver S)
    (M₁ : StackFiniteLocallyFreeModule X.X) :
    (M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (((SheafOfModules.toSheaf
        (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
          M₁.carrier).obj ⋙ CategoryTheory.forget AddCommGrpCat) :=
  eqToIso (congrArg (· ⋙ CategoryTheory.forget AddCommGrpCat) (by
    rw [← bundleSectionSheaf_obj, bundleSectionSheaf_def]))

/-- The functor from the total space of a bundle package to the discrete
pseudofunctor of sections of its module, induced by the universal section. -/
private noncomputable def quotientPartChartSections {S : Scheme.{0}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r₁ : ℕ} (M₁ : StackFiniteLocallyFreeModule X.X)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁) :
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₁ := forgetMod.obj M₁.carrier
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    V₁.total.toSchPseudofunctor.CoGrothendieck ⥤ sections.CoGrothendieck where
  obj y := ⟨(Pseudofunctor.CoGrothendieck.map V₁.proj).obj y,
    ULift.up (ULift.up (Discrete.mk ((quotientPartSectionsIso X M₁).hom.app (op _)
      (V₁.universal.1 (op y)))))⟩
  map φ := by
    refine ⟨(Pseudofunctor.CoGrothendieck.map V₁.proj).map φ, ⟨⟨?_⟩⟩⟩
    show (quotientPartSectionsIso X M₁).hom.app (op _) (V₁.universal.1 (op _)) =
      ((((SheafOfModules.toSheaf
        (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
          M₁.carrier).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map V₁.proj).map φ).op
        ((quotientPartSectionsIso X M₁).hom.app (op _) (V₁.universal.1 (op _))))
    have hnat := ConcreteCategory.congr_hom ((quotientPartSectionsIso X M₁).hom.naturality
      (((Pseudofunctor.CoGrothendieck.map V₁.proj).map φ).op))
      (V₁.universal.1 (op _))
    calc (quotientPartSectionsIso X M₁).hom.app (op _) (V₁.universal.1 (op _))
        = (quotientPartSectionsIso X M₁).hom.app (op _)
            (((Pseudofunctor.CoGrothendieck.map V₁.proj).op ⋙
              (M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)).map
              φ.op (V₁.universal.1 (op _))) :=
          congrArg _ (V₁.universal.property φ.op).symm
      _ = _ := hnat
  map_id y := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext
    · apply_fun ULiftHom.equiv.inverse.map using ULiftHom.equiv.inverse.map_injective
      change ULiftHom.down.map _ = ULiftHom.down.map _
      congr
    · simp
  map_comp φ ψ := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext
    · apply_fun ULiftHom.equiv.inverse.map using ULiftHom.equiv.inverse.map_injective
      change ULiftHom.down.map _ = ULiftHom.down.map _
      congr
    · show (Pseudofunctor.CoGrothendieck.map V₁.proj).map (φ ≫ ψ) =
        (Pseudofunctor.CoGrothendieck.map V₁.proj).map φ ≫
          (Pseudofunctor.CoGrothendieck.map V₁.proj).map ψ
      exact Functor.map_comp _ _ _

/-- The quotient part exists for every choice of modules, map and total-space
package over a Deligne--Mumford stack, and its ambient stack is over the base
scheme via the ambient projection followed by the structure map of `X`. -/
theorem behrendFantechiQuotientPart_exists_over {S : Scheme.{0}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r₁ : ℕ}
    (M₀ M₁ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁) :
    ∃ Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁,
      Q.ambient.toBase = Q.ambientProj.vcomp X.toBase := by
  classical
  let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let forgetMod := SheafOfModules.toSheaf
    (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
  let A₀ := forgetMod.obj M₀.carrier
  let A₁ := forgetMod.obj M₁.carrier
  let dAb : A₀ ⟶ A₁ := forgetMod.map δ
  obtain ⟨chartMap, ⟨chartData⟩⟩ := abelianQuotient_trivialTorsorChart J A₀ A₁ dAb
  have : ∀ b : LocallyDiscrete X.X.toSchPseudofunctor.CoGrothendieckᵒᵖ,
      IsGroupoid ((abelianQuotientStack J A₀ A₁ dAb).obj b) :=
    fun b => abelianQuotientStack_isGroupoid J A₀ A₁ dAb b.as.unop
  have : ∀ b : LocallyDiscrete X.X.toSchPseudofunctor.CoGrothendieckᵒᵖ,
      LocallySmall.{0} ((abelianQuotientStack J A₀ A₁ dAb).obj b) := by
    intro b
    constructor
    intro y z
    by_cases h : Nonempty (y ⟶ z)
    · obtain ⟨φ⟩ := h
      have : IsIso φ := IsGroupoid.all_isIso φ
      have : Small.{0} (y ⟶ y) :=
        abelianQuotientStack_small_end J A₀ A₁ dAb b.as.unop y
      exact small_of_injective (f := fun ψ : y ⟶ z => ψ ≫ inv φ)
        (fun ψ ψ' hψ => (cancel_mono (inv φ)).mp hψ)
    · have : IsEmpty (y ⟶ z) := ⟨fun f => h ⟨f⟩⟩
      exact ⟨⟨PEmpty, ⟨Equiv.equivOfIsEmpty _ _⟩⟩⟩
  let Q₀ := abelianQuotientStack J A₀ A₁ dAb
  have hQstk : Q₀.IsStack J := abelianQuotientStack_isStack J A₀ A₁ dAb
  have hle : ((Pseudofunctor.CoGrothendieck.forget
        X.X.toSchPseudofunctor).inducedTopology Scheme.fppfTopology) ≤ J :=
    Functor.inducedTopology_le_restrictedTopology
  have hQstk' : Q₀.IsStack ((Pseudofunctor.CoGrothendieck.forget
      X.X.toSchPseudofunctor).inducedTopology Scheme.fppfTopology) :=
    { toIsPrestack := Pseudofunctor.IsPrestack.of_le hle,
      essSurj_of_sieve := fun {S} R hR =>
        Pseudofunctor.IsStack.essSurj_of_sieve Q₀ R (hle S hR) }
  obtain ⟨T⟩ := totalModel_nonempty X.X Q₀ hQstk'
  let chartSections := quotientPartChartSections X hX M₁ V₁
  have hsec : chartSections ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.map V₁.proj := rfl
  have hG : (chartSections ⋙ Pseudofunctor.CoGrothendieck.map chartMap) ⋙
        Pseudofunctor.CoGrothendieck.forget Q₀ =
      Pseudofunctor.CoGrothendieck.map V₁.proj := by
    rw [Functor.assoc, Pseudofunctor.CoGrothendieck.map_comp_forget]
    exact hsec
  obtain ⟨L⟩ := lift_nonempty T V₁.total V₁.proj
    (chartSections ⋙ Pseudofunctor.CoGrothendieck.map chartMap) hG
  refine ⟨{
            ambient := ⟨T.ambient, T.proj.vcomp X.toBase⟩, ambientProj := T.proj,
            bundle := ⟨V₁.total, V₁.proj.vcomp X.toBase⟩,
            quotient := StackOver.Hom.mk' L.map (fun T' x =>
              Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S)
                ((X.toBase.app (.mk (op T'))).toFunctor.map
                  ((CategoryTheory.Cat.Hom.toNatIso
                    (CategoryTheory.Pseudofunctor.StrongTrans.isoApp L.triangle
                      (.mk (op T')))).hom.app x))),
            projection := Over.homMk V₁.proj rfl, bundleEq := rfl,
            projectionEq := rfl, quotientChartMap := chartMap,
            quotientTrivialization := chartData.trivialization,
            quotientRestriction := chartData.naturality,
            quotientChartEquiv := T.equiv,
            quotientChartSections := chartSections,
            quotientHeQ := eqToIso T.over, quotientSectionProjection := rfl,
            quotientTriangle := L.triangle, quotientCommutation := L.comm,
            quotientUniversalSection := by
              intro _ _ _ y
              show HEq ((quotientPartSectionsIso X M₁).hom.app
                  (op ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y))
                  (V₁.universal.1 (op y))) (V₁.universal.1 (op y))
              simp only [quotientPartSectionsIso]
              have hgen : ∀ {F G :
                    X.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type}
                  (h : F = G) (Z : X.X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
                  (s : F.obj Z),
                  HEq ((eqToIso h).hom.app Z s) s := by
                intro F G h Z s
                cases h
                exact HEq.rfl
              exact hgen _ _ _,
            quotientCommutationLaw := L.law }, rfl⟩

/-- The quotient part exists for every choice of modules, map and total-space
package over a Deligne--Mumford stack. -/
theorem behrendFantechiQuotientPart_exists {S : Scheme.{0}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r₁ : ℕ}
    (M₀ M₁ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁) :
    Nonempty (BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁) := by
  obtain ⟨Q, -⟩ := behrendFantechiQuotientPart_exists_over X hX M₀ M₁ δ V₁
  exact ⟨Q⟩

end HodgeAtoms.Stack

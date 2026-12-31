module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_top_sections_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_canonical_isomorphism_linear.resolution_covariance
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.smooth_form_acyclicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating.api
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.api

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Limits
open scoped Manifold ContDiff
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.global_sections_corepresented (globalSectionsCorepresented)

namespace HodgeAtoms

/-- Naturality of the derived-to-resolution comparison for a resolution map: for `c : ℂ`,
composing the canonical Dolbeault isomorphism with the inverse of the `q`-th homology
isomorphism `H^q(G) -> H^q(K)` (induced by `dolbeaultTopSectionsComparison` followed by
the canonical isomorphism commuting `q`-th homology with forgetting scalars) carries the
map induced by a sheaf endomorphism `m` (multiplication by the constant holomorphic
function `c` on each open set) on the `q`-th right-derived global sections to the map
induced on `q`-th homology by a chain endomorphism `b` of the terminal-sections complex
whose components are, under the terminal-sections comparison, multiplication by `c` on the
native smooth Dolbeault complex. Equivalently, the canonical isomorphism carries
`H^q(m)` to the transport of `H^q(b)` along that homology isomorphism. -/
@[blueprint "dolbeault_canonical_isomorphism_linear.resolution_naturality"]
theorem dolbeaultResolution_naturality
    (n p q : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).Additive]
    (c : ℂ) :
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let eval := (sheafSections J AddCommGrpCat.{0}).obj (op (⊤ : Opens Y))
    let F := (SheafOfModules.toSheaf _).obj (HodgeAtoms.holomorphicFormSheaf n p Y)
    let forgetScalars := forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}
    letI : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
    let L := ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p)
    let eForms := (HodgeAtoms.dolbeaultTopSectionsComparison (E := Fin n → ℂ) Y p).choose
    let K := TauCeti.dolbeaultComplex (Fin n → ℂ) Y ℂ p
    let eForget : ((forgetScalars.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology q ≅
        forgetScalars.obj (K.homology q) := (K.sc q).mapHomologyIso forgetScalars
    let H := (Sheaf.Γ J AddCommGrpCat.{0}).rightDerived q
    let G := (eval.mapHomologicalComplex (ComplexShape.up ℕ)).obj L
    let toDolbeault := (HomologicalComplex.homologyMapIso eForms q ≪≫ eForget).addCommGroupIsoToAddEquiv
    let canonical := dolbeaultCohomology_canonicalIsomorphism n p q Y
    ∀ (m : F ⟶ F),
      (∀ (U : (Opens Y)ᵒᵖ) (x : (holomorphicFormSheaf n p Y).val.obj U),
        m.hom.app U x =
          algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj U) c • x) →
      ∀ (b : G ⟶ G),
        (∀ (r : ℕ) (y : G.X r),
          eForms.hom.f r (b.f r y) = (c • (show K.X r from eForms.hom.f r y) : K.X r)) →
        ∀ x : H.obj F,
          toDolbeault.symm (canonical ((H.map m).hom x)) =
            HomologicalComplex.homologyMap b q (toDolbeault.symm (canonical x)) := by
  intro J eval F forgetScalars L eForms K eForget H G toDolbeault canonical m hm b hb x
  letI : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
  -- The scalar chain endomorphism of the Dolbeault sheaf complex, before forgetting scalars.
  let D := HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p
  let ψD : D ⟶ D :=
    { f := fun r => ⟨⟨fun U => c • 𝟙 ((D.X r).obj.obj U), fun {U V} i => by
        ext φ
        simp [map_smul]⟩⟩,
      comm' := fun r s _ => by
        apply CategoryTheory.Sheaf.hom_ext
        ext U φ
        show (D.d r s).hom.app U (c • φ) = c • (D.d r s).hom.app U φ
        exact map_smul _ _ _ }
  let ψL : L ⟶ L :=
    ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).map ψD
  have hψapp : ∀ (r : ℕ) (U : (Opens Y)ᵒᵖ) (φ : (L.X r).obj.obj U),
      (ψL.f r).hom.app U φ = c • (show (D.X r).obj.obj U from φ) := by
    intro r U φ
    show (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map (c • 𝟙 ((D.X r).obj.obj U)) φ =
      c • (show (D.X r).obj.obj U from φ)
    simp
  -- The augmentation used in the canonical isomorphism.
  let exactness := HodgeAtoms.localDolbeaultExactness n p Y
  let eAug := exactness.choose
  have he := exactness.choose_spec
  letI : Mono eAug := he.2.1
  have hψaug : eAug ≫ ψL.f 0 = m ≫ eAug := by
    apply CategoryTheory.Sheaf.hom_ext
    ext U s
    show (ψL.f 0).hom.app U (eAug.hom.app U s) = eAug.hom.app U (m.hom.app U s)
    rw [hψapp 0 U (eAug.hom.app U s)]
    apply Subtype.ext
    apply Subtype.ext
    funext x
    ext v
    calc ((c • (show (D.X 0).obj.obj U from eAug.hom.app U s)).val.val x v)
        = c • ((eAug.hom.app U s).val.val x v) := rfl
      _ = c • (HodgeAtoms.holomorphicFormValue n p Y U.unop s x v) :=
          congrArg (fun u : ℂ => c • u)
            ((he.1 U.unop s x v).trans
              (congrArg (fun F => F v)
                (HodgeAtoms.holomorphicFormValue_apply n p Y U.unop s x).symm))
      _ = HodgeAtoms.holomorphicFormValue n p Y U.unop
            ((algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj.obj U) c) •
              (show (holomorphicFormSheaf n p Y).val.obj U from s)) x v := by
          rw [HodgeAtoms.holomorphicFormValue_smul,
            TauCeti.holomorphicStructureSheaf.algebraMap_apply]
          rfl
      _ = (eAug.hom.app U (m.hom.app U s)).val.val x v :=
          (congrArg (fun t => HodgeAtoms.holomorphicFormValue n p Y U.unop t x v) (hm U s).symm).trans
            ((congrArg (fun F => F v)
              (HodgeAtoms.holomorphicFormValue_apply n p Y U.unop (m.hom.app U s) x)).trans
              (he.1 U.unop (m.hom.app U s) x v).symm)
  -- Identify the evaluation of ψL with b, by cancelling the eForms components.
  have heForms := (HodgeAtoms.dolbeaultTopSectionsComparison (E := Fin n → ℂ) Y p).choose_spec
  have hbψ : ∀ (r : ℕ) (y : G.X r),
      eForms.hom.f r (((eval.mapHomologicalComplex (ComplexShape.up ℕ)).map ψL).f r y) =
        (c • (show K.X r from eForms.hom.f r y) : K.X r) := by
    intro r y
    have hinj : Function.Injective
        (TauCeti.dolbeaultComplexXIso (E := Fin n → ℂ) (M := Y) (F := ℂ) p r).hom := by
      intro a₁ a₂ h
      have h2 := congrArg (TauCeti.dolbeaultComplexXIso (E := Fin n → ℂ) (M := Y) (F := ℂ) p r).inv h
      simpa using h2
    apply hinj
    rw [map_smul]
    ext x v
    calc ((TauCeti.dolbeaultComplexXIso (E := Fin n → ℂ) (M := Y) (F := ℂ) p r).hom
          (eForms.hom.f r (((eval.mapHomologicalComplex (ComplexShape.up ℕ)).map ψL).f r y))).val.val x v
        = (((eval.mapHomologicalComplex (ComplexShape.up ℕ)).map ψL).f r y).val.val ⟨x, trivial⟩ v :=
          heForms r (((eval.mapHomologicalComplex (ComplexShape.up ℕ)).map ψL).f r y) x v
      _ = c • y.val.val ⟨x, trivial⟩ v :=
          congrArg (fun t : (D.X r).obj.obj (op ⊤) => t.val.val ⟨x, trivial⟩ v)
            (hψapp r (op ⊤) (show (L.X r).obj.obj (op ⊤) from y))
      _ = c • (((TauCeti.dolbeaultComplexXIso (E := Fin n → ℂ) (M := Y) (F := ℂ) p r).hom
            (eForms.hom.f r y)).val.val x v) :=
          congrArg (fun u : ℂ => c • u) (heForms r y x v).symm
      _ = ((c • (TauCeti.dolbeaultComplexXIso (E := Fin n → ℂ) (M := Y) (F := ℂ) p r).hom
            (eForms.hom.f r y)).val.val x v) := rfl
  have hb_eq : b = (eval.mapHomologicalComplex (ComplexShape.up ℕ)).map ψL := by
    apply HomologicalComplex.hom_ext
    intro r
    ext y
    have hc : eForms.hom.f r (b.f r y) =
        eForms.hom.f r (((eval.mapHomologicalComplex (ComplexShape.up ℕ)).map ψL).f r y) := by
      rw [hb r y, hbψ r y]
    have hcan : ∀ w : G.X r, eForms.inv.f r (eForms.hom.f r w) = w := by
      intro w
      have h := HomologicalComplex.congr_hom eForms.hom_inv_id r
      have hw := ConcreteCategory.congr_hom h w
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
        AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using hw
    have h2 := congrArg (fun z => eForms.inv.f r z) hc
    simpa only [hcan] using h2
  -- Rebuild the pieces of the canonical isomorphism.
  let hAug := he.2.2.1.choose
  have hex0 : (ShortComplex.mk eAug (L.d 0 1) hAug).Exact := he.2.2.1.choose_spec
  have hex : ∀ j, L.ExactAt (j + 1) := he.2.2.2.2.2.1
  let P := (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))
  let eSections := (globalSectionsCorepresented J (T := (⊤ : Opens Y)) isTerminalTop).choose
  letI : eval.Additive := Functor.additive_of_iso eSections
  let corep : (eval ⋙ forget AddCommGrpCat).CorepresentableBy P :=
    (Functor.CorepresentableBy.coyoneda (op P)).ofIso
      (Functor.isoWhiskerRight eSections (forget AddCommGrpCat))
  let eResolution := CochainComplex.extAddEquivHomologyOfResolution
    (K := L) (P := P) eAug hAug hex0 hex
    (fun j k => HodgeAtoms.dolbeaultSheafComplex_smoothFormAcyclicity Y p j (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k)))
    eval corep q
  let eDerivedIso := (sheaf_cohomology_derived_sections (TopCat.of Y)).choose q
  let eDerived := eDerivedIso.app F
  have heDerivedNat :=
    (sheaf_cohomology_derived_sections (TopCat.of Y)).choose_spec.2.2 q F m
  let eExt : ((Sheaf.functorH J q).obj F) ≃+ Sheaf.H.{0} F q := by
    have hF := Sheaf.functorH_obj_coe J q F
    cases hF
    exact AddEquiv.refl _
  have hcanon : ∀ z : H.obj F, toDolbeault.symm (canonical z) =
      eResolution (eExt (eDerived.symm.addCommGroupIsoToAddEquiv z)) :=
    HodgeAtoms.dolbeaultCohomology_canonicalIsomorphism_apply n p q Y
  -- The Ext class corresponding to x.
  let a0 : CategoryTheory.Abelian.Ext P F q :=
    eExt (eDerived.symm.addCommGroupIsoToAddEquiv x)
  have hderived : eExt (eDerived.symm.addCommGroupIsoToAddEquiv ((H.map m).hom x)) =
      a0.comp (CategoryTheory.Abelian.Ext.mk₀ m) (add_zero q) := by
    have hu : eDerived.hom (((Sheaf.functorH J q).map m).hom
          (eDerived.symm.addCommGroupIsoToAddEquiv x)) = (H.map m).hom x := by
      have h := ConcreteCategory.congr_hom heDerivedNat
        (eDerived.symm.addCommGroupIsoToAddEquiv x)
      have hx : eDerived.hom (eDerived.symm.addCommGroupIsoToAddEquiv x) = x := by
        have h1 := ConcreteCategory.congr_hom eDerived.inv_hom_id x
        simpa using h1
      calc eDerived.hom (((Sheaf.functorH J q).map m).hom
            (eDerived.symm.addCommGroupIsoToAddEquiv x))
          = (H.map m).hom (eDerived.hom (eDerived.symm.addCommGroupIsoToAddEquiv x)) := h
        _ = (H.map m).hom x := congrArg (fun z => (H.map m).hom z) hx
    have h2 : ((Sheaf.functorH J q).map m).hom (eDerived.symm.addCommGroupIsoToAddEquiv x) =
        eDerived.symm.addCommGroupIsoToAddEquiv ((H.map m).hom x) := by
      have hc := congrArg (fun z => eDerived.inv.hom z) hu
      simpa using hc
    calc eExt (eDerived.symm.addCommGroupIsoToAddEquiv ((H.map m).hom x))
        = eExt (((Sheaf.functorH J q).map m).hom (eDerived.symm.addCommGroupIsoToAddEquiv x)) := by
          rw [h2]
      _ = Sheaf.H.map m q a0 := rfl
      _ = a0.comp (CategoryTheory.Abelian.Ext.mk₀ m) (add_zero q) :=
          Sheaf.H.map_apply m a0
  have hcov := HodgeAtoms.extAddEquivHomologyOfResolution_comp_mk₀ eAug hAug hex0 hex
    (fun j k => HodgeAtoms.dolbeaultSheafComplex_smoothFormAcyclicity Y p j (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k)))
    eval corep hψaug q a0
  calc toDolbeault.symm (canonical ((H.map m).hom x))
      = eResolution (a0.comp (CategoryTheory.Abelian.Ext.mk₀ m) (add_zero q)) := by
        rw [hcanon, hderived]
    _ = HomologicalComplex.homologyMap
          ((eval.mapHomologicalComplex (ComplexShape.up ℕ)).map ψL) q (eResolution a0) := hcov
    _ = HomologicalComplex.homologyMap b q (toDolbeault.symm (canonical x)) := by
        rw [← hb_eq, hcanon]

end HodgeAtoms

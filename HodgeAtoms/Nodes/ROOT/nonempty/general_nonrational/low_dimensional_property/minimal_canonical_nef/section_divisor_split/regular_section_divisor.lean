module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Hironaka.Scheme.Modules.IdealSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor»
    (X : Scheme.{0}) (L : X.Modules)
    (hInv : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf))
    (s : L.sections)
    (hRegular : Mono (L.unitHomEquiv.symm s)) :
    ∃! I : X.IdealSheafData,
      I.IsEffectiveCartierIdeal ∧
      (∀ U : X.affineOpens,
        let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
        let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
        let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
        let sectionMap : O ⟶ L := L.unitHomEquiv.symm s
        let sigma : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ⟶ O :=
          (@MonoidalClosed.pre X.Modules (inferInstance) mon L O (mc.closed L) (mc.closed O)
            sectionMap).app O ≫
            (@MonoidalClosed.unitIsoSelf X.Modules (inferInstance) mon O (mc.closed O)).hom
        I.ideal U = Ideal.span (Set.range fun t =>
          (show Γ(X, U.1) from sigma.val.app (.op U.1) t))) ∧
      I.subscheme =
        «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
          X L hInv (s.val (Opposite.op ⊤)) ∧
      ∃! φ :
        (@ihom X.Modules (inferInstance)
          (TauCeti.SheafOfModules.monoidalCategory X.sheaf) I.toModules
          ((TauCeti.SheafOfModules.monoidalClosed X.sheaf).closed I.toModules)).obj
            (SheafOfModules.unit X.ringCatSheaf) ≅ L,
        (@ihom.adjunction X.Modules (inferInstance)
          (TauCeti.SheafOfModules.monoidalCategory X.sheaf) I.toModules
          ((TauCeti.SheafOfModules.monoidalClosed X.sheaf).closed I.toModules)).homEquiv
            (SheafOfModules.unit X.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
                (TauCeti.SheafOfModules.monoidalCategory X.sheaf).toMonoidalCategoryStruct
                I.toModules).hom ≫
              (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage
                I.toSubmodule.ι) ≫ φ.hom = L.unitHomEquiv.symm s := by
  classical
  -- the local triviality hypothesis makes `L` an invertible sheaf
  have hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L := by
    rw [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover]
    let ι : Type 0 := {U : X.affineOpens //
        Nonempty (L.restrict (U.1.ι) ≅ SheafOfModules.unit (U.1.toScheme).ringCatSheaf)}
    refine ⟨ι, fun U : ι => U.1.1, ?_, ?_⟩
    · refine TopologicalSpace.IsOpenCover.mk (X := X) ?_
      rw [← TopologicalSpace.Opens.coe_eq_univ, TopologicalSpace.Opens.coe_iSup]
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨U, hxU, hU⟩ := hInv x
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
    · intro i
      exact ⟨i.property.some.symm⟩
  let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
  let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let sectionMap : O ⟶ L := L.unitHomEquiv.symm s
  -- the zero scheme of the section is cut out by an effective Cartier ideal
  have hZero :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier»
      X L hInv s hRegular
  rcases hZero with ⟨hSigma, hImageFactor, D, hLocalIdeal, hEmbeddingData, hInvertible,
    hSameZeroScheme, hCartier⟩
  rcases hEmbeddingData with ⟨e, hEmbeddingSquare, hInducedIso⟩
  -- the dual of the section map
  let sigmaProvider : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ⟶ O :=
    (@MonoidalClosed.pre X.Modules (inferInstance) mon L O (mc.closed L) (mc.closed O)
      sectionMap).app O ≫
      (@MonoidalClosed.unitIsoSelf X.Modules (inferInstance) mon O (mc.closed O)).hom
  have hConvention : sigmaProvider =
      ((@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance) mon.toMonoidalCategoryStruct
        ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O)).inv ≫
        mon.toMonoidalCategoryStruct.whiskerRight sectionMap
          ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O) ≫
        (@ihom.ev X.Modules (inferInstance) mon L (mc.closed L)).app O) := by
    dsimp [sigmaProvider]
    let K := (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O
    let J := (@ihom X.Modules (inferInstance) mon O (mc.closed O)).obj O
    have hUnitEval :
        (@MonoidalClosed.unitIsoSelf X.Modules (inferInstance) mon O (mc.closed O)).hom =
          (@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance)
            mon.toMonoidalCategoryStruct J).inv ≫
            (@ihom.ev X.Modules (inferInstance) mon O (mc.closed O)).app O := by
      exact conjugateEquiv_adjunction_id (ihom.adjunction O)
        (MonoidalCategory.leftUnitorNatIso X.Modules).inv O
    have hPre :
        mon.toMonoidalCategoryStruct.whiskerLeft O
            ((@MonoidalClosed.pre X.Modules (inferInstance) mon L O
              (mc.closed L) (mc.closed O) sectionMap).app O) ≫
          (@ihom.ev X.Modules (inferInstance) mon O (mc.closed O)).app O =
        mon.toMonoidalCategoryStruct.whiskerRight sectionMap K ≫
          (@ihom.ev X.Modules (inferInstance) mon L (mc.closed L)).app O :=
      MonoidalClosed.id_tensor_pre_app_comp_ev
        (C := X.Modules) (A := L) (B := O) sectionMap O
    have hNat :
        (@MonoidalClosed.pre X.Modules (inferInstance) mon L O
            (mc.closed L) (mc.closed O) sectionMap).app O ≫
          (@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance)
            mon.toMonoidalCategoryStruct J).inv =
        (@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance)
          mon.toMonoidalCategoryStruct K).inv ≫
          mon.toMonoidalCategoryStruct.whiskerLeft O
            ((@MonoidalClosed.pre X.Modules (inferInstance) mon L O
              (mc.closed L) (mc.closed O) sectionMap).app O) :=
      MonoidalCategory.leftUnitor_inv_naturality _
    calc
      (@MonoidalClosed.pre X.Modules (inferInstance) mon L O
          (mc.closed L) (mc.closed O) sectionMap).app O ≫
          (@MonoidalClosed.unitIsoSelf X.Modules (inferInstance) mon O (mc.closed O)).hom
          = (@MonoidalClosed.pre X.Modules (inferInstance) mon L O
              (mc.closed L) (mc.closed O) sectionMap).app O ≫
              (@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance)
                mon.toMonoidalCategoryStruct J).inv ≫
                (@ihom.ev X.Modules (inferInstance) mon O (mc.closed O)).app O := by
            rw [hUnitEval]
      _ = (@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance)
            mon.toMonoidalCategoryStruct K).inv ≫
            (mon.toMonoidalCategoryStruct.whiskerLeft O
              ((@MonoidalClosed.pre X.Modules (inferInstance) mon L O
                (mc.closed L) (mc.closed O) sectionMap).app O) ≫
              (@ihom.ev X.Modules (inferInstance) mon O (mc.closed O)).app O) := by
          calc
            _ = ((@MonoidalClosed.pre X.Modules (inferInstance) mon L O
                    (mc.closed L) (mc.closed O) sectionMap).app O ≫
                  (@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance)
                    mon.toMonoidalCategoryStruct J).inv) ≫
                (@ihom.ev X.Modules (inferInstance) mon O (mc.closed O)).app O := by
              simp only [Category.assoc]
            _ = ((@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance)
                    mon.toMonoidalCategoryStruct K).inv ≫
                  mon.toMonoidalCategoryStruct.whiskerLeft O
                    ((@MonoidalClosed.pre X.Modules (inferInstance) mon L O
                      (mc.closed L) (mc.closed O) sectionMap).app O)) ≫
                (@ihom.ev X.Modules (inferInstance) mon O (mc.closed O)).app O := by
              rw [hNat]
            _ = _ := by simp only [Category.assoc]
      _ = (@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance)
            mon.toMonoidalCategoryStruct K).inv ≫
            (mon.toMonoidalCategoryStruct.whiskerRight sectionMap K ≫
              (@ihom.ev X.Modules (inferInstance) mon L (mc.closed L)).app O) := by
          rw [hPre]
  -- the dual of the section map is the composite of the isomorphism with the ideal sheaf
  have hAssembly : ∀ (A : X.Modules) (σ : A ⟶ O) (D : X.IdealSheafData)
      (e : Abelian.image σ ≅ D.toModules),
      (Scheme.Modules.toPresheafOfModules X).map e.hom ≫ D.toSubmodule.ι =
        (Scheme.Modules.toPresheafOfModules X).map (Abelian.image.ι σ) →
      IsIso (Abelian.factorThruImage σ ≫ e.hom) →
      ∃ τ : A ≅ D.toModules,
        σ = τ.hom ≫
          (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage
            (X := D.toModules) (Y := O) D.toSubmodule.ι := by
    intro A σ D e hSquare hInduced
    have : IsIso (Abelian.factorThruImage σ ≫ e.hom) := hInduced
    let inclusion : D.toModules ⟶ O :=
      (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage
        D.toSubmodule.ι
    let F := Scheme.Modules.toPresheafOfModules X
    have hMapInclusion : F.map inclusion = D.toSubmodule.ι :=
      Functor.FullyFaithful.map_preimage _ _
    have hEmbed : e.hom ≫ inclusion = Abelian.image.ι σ := by
      apply F.map_injective
      rw [Functor.map_comp, hMapInclusion]
      exact hSquare
    refine ⟨asIso (Abelian.factorThruImage σ ≫ e.hom), ?_⟩
    change σ = (Abelian.factorThruImage σ ≫ e.hom) ≫ inclusion
    rw [Category.assoc, hEmbed, Abelian.image.fac]
  obtain ⟨τ, hPresentation⟩ := hAssembly _ sigmaProvider D e hEmbeddingSquare hInducedIso
  let inclusion : D.toModules ⟶ O :=
    (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage D.toSubmodule.ι
  have hPresentation' :
      ((@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance) mon.toMonoidalCategoryStruct
        ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O)).inv ≫
        mon.toMonoidalCategoryStruct.whiskerRight sectionMap
          ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O) ≫
        (@ihom.ev X.Modules (inferInstance) mon L (mc.closed L)).app O) = τ.hom ≫ inclusion := by
    calc
      _ = sigmaProvider := hConvention.symm
      _ = τ.hom ≫ inclusion := hPresentation
  -- the section is the image of the canonical section of the ideal sheaf
  obtain ⟨hexists, hiso, _himage⟩ :=
    @section_isomorphism X L hL sectionMap hRegular D hCartier τ hPresentation'
  -- the witness
  have hWitness : D.IsEffectiveCartierIdeal ∧
      (∀ U : X.affineOpens,
        let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
        let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
        let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
        let sectionMap : O ⟶ L := L.unitHomEquiv.symm s
        let sigma : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ⟶ O :=
          (@MonoidalClosed.pre X.Modules (inferInstance) mon L O (mc.closed L) (mc.closed O)
            sectionMap).app O ≫
            (@MonoidalClosed.unitIsoSelf X.Modules (inferInstance) mon O (mc.closed O)).hom
        D.ideal U = Ideal.span (Set.range fun t =>
          (show Γ(X, U.1) from sigma.val.app (.op U.1) t))) ∧
      D.subscheme =
        «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
          X L hInv (s.val (Opposite.op ⊤)) ∧
      (∃! φ : (@ihom X.Modules (inferInstance) mon D.toModules (mc.closed D.toModules)).obj O ≅ L,
        (@ihom.adjunction X.Modules (inferInstance) mon D.toModules (mc.closed D.toModules)).homEquiv
            O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct D.toModules).hom ≫ inclusion) ≫ φ.hom =
              L.unitHomEquiv.symm s) := by
    refine ⟨hCartier, hLocalIdeal, hSameZeroScheme, ?_⟩
    obtain ⟨φ₀, hφ₀, huniqφ⟩ := hexists
    have hφ₀iso : IsIso φ₀ := hiso φ₀ hφ₀
    let φ₀Iso :
        (@ihom X.Modules (inferInstance) mon D.toModules (mc.closed D.toModules)).obj O ≅ L :=
      asIso φ₀
    refine ⟨φ₀Iso, hφ₀, ?_⟩
    intro φ hφ
    apply Iso.ext
    exact huniqφ φ.hom hφ
  refine ⟨D, hWitness, ?_⟩
  -- uniqueness of the ideal sheaf
  intro I' hI'
  rcases hI' with ⟨hCartier', hLocalIdeal', hSubscheme', hφ'⟩
  obtain ⟨φ', hφ', _⟩ := hφ'
  let canonicalI' : O ⟶ (@ihom X.Modules (inferInstance) mon I'.toModules (mc.closed I'.toModules)).obj O :=
    (@ihom.adjunction X.Modules (inferInstance) mon I'.toModules (mc.closed I'.toModules)).homEquiv
      O O
      ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
        mon.toMonoidalCategoryStruct I'.toModules).hom ≫
          (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage
            I'.toSubmodule.ι)
  let ψ : (@ihom X.Modules (inferInstance) mon I'.toModules (mc.closed I'.toModules)).obj O ≅ L :=
    φ'
  have hψ : canonicalI' ≫ ψ.hom = L.unitHomEquiv.symm s := hφ'
  have hIdeal : I'.ideal = D.ideal := by
    funext U
    rw [hLocalIdeal' U, hLocalIdeal U]
    rfl
  exact Scheme.IdealSheafData.ext hIdeal

end


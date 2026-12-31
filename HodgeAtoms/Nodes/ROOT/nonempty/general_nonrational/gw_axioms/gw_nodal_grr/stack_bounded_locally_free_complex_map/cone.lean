module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.Algebra.Homology.HomotopyCofiber

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

instance hasBinaryBiproducts_smallSiteModules' (Z : StackInGroupoids.{u}) :
    HasBinaryBiproducts (SheafOfModules.{u + 1} (structureSheaf Z.toSchPseudofunctor)) :=
  HasBinaryBiproducts.of_hasBinaryProducts

namespace StackBoundedLocallyFreeComplex

variable {X : StackInGroupoids.{u}}

/-- The mapping cone of a morphism of bounded complexes of Cartesian finite locally free modules. -/
noncomputable def mappingCone {K L : StackBoundedLocallyFreeComplex X}
    (f : StackBoundedLocallyFreeComplexMap K L) :
    StackBoundedLocallyFreeComplex X := by
  letI : HasBinaryBiproducts (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))) :=
    hasBinaryBiproducts_bigSiteModules X
  letI : HasBinaryBiproducts (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) :=
    hasBinaryBiproducts_smallSiteModules' X
  let A : ℤ → StackFiniteLocallyFreeModule X := fun i => K.term (i + 1)
  let B : ℤ → StackFiniteLocallyFreeModule X := fun i => L.term i
  let T : ℤ → StackFiniteLocallyFreeModule X := fun i =>
    stackFiniteLocallyFree_biprod (A i) (B i)
  let β : ∀ i, (T i).carrier ≅ (A i).carrier ⊞ (B i).carrier :=
    fun i => biprodCarrierIso (Z := X) (A i) (B i)
  let pA : ∀ i, (T i).carrier ⟶ (A i).carrier :=
    fun i => (β i).hom ≫ biprod.fst
  let pB : ∀ i, (T i).carrier ⟶ (B i).carrier :=
    fun i => (β i).hom ≫ biprod.snd
  let qA : ∀ i, (A i).carrier ⟶ (T i).carrier :=
    fun i => biprod.inl ≫ (β i).inv
  let qB : ∀ i, (B i).carrier ⟶ (T i).carrier :=
    fun i => biprod.inr ≫ (β i).inv
  have hqApA : ∀ i, qA i ≫ pA i = 𝟙 (A i).carrier := by
    intro i
    dsimp only [qA, pA]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst]
  have hqApB : ∀ i, qA i ≫ pB i = 0 := by
    intro i
    dsimp only [qA, pB]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd]
  have hqBpA : ∀ i, qB i ≫ pA i = 0 := by
    intro i
    dsimp only [qB, pA]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_fst]
  have hqBpB : ∀ i, qB i ≫ pB i = 𝟙 (B i).carrier := by
    intro i
    dsimp only [qB, pB]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_snd]
  have hpq : ∀ i, pA i ≫ qA i + pB i ≫ qB i = 𝟙 (T i).carrier := by
    intro i
    have hterm1 : pA i ≫ qA i =
        (β i).hom ≫ (biprod.fst ≫ biprod.inl) ≫ (β i).inv := by
      dsimp only [pA, qA]
      simp only [Category.assoc]
    have hterm2 : pB i ≫ qB i =
        (β i).hom ≫ (biprod.snd ≫ biprod.inr) ≫ (β i).inv := by
      dsimp only [pB, qB]
      simp only [Category.assoc]
    rw [hterm1, hterm2]
    calc
      ((β i).hom ≫ (biprod.fst ≫ biprod.inl) ≫ (β i).inv) +
          (β i).hom ≫ (biprod.snd ≫ biprod.inr) ≫ (β i).inv
          = (β i).hom ≫ ((biprod.fst ≫ biprod.inl) ≫ (β i).inv) +
              (β i).hom ≫ ((biprod.snd ≫ biprod.inr) ≫ (β i).inv) := by
            rw [Category.assoc, Category.assoc]
      _ = (β i).hom ≫ (((biprod.fst ≫ biprod.inl) ≫ (β i).inv) +
              ((biprod.snd ≫ biprod.inr) ≫ (β i).inv)) := by
            rw [← Preadditive.comp_add]
      _ = (β i).hom ≫ ((biprod.fst ≫ biprod.inl) +
              (biprod.snd ≫ biprod.inr)) ≫ (β i).inv := by
            rw [Preadditive.add_comp]
      _ = (β i).hom ≫ 𝟙 ((A i).carrier ⊞ (B i).carrier) ≫ (β i).inv := by
            rw [biprod.total]
      _ = 𝟙 (T i).carrier := by
            rw [Category.id_comp, Iso.hom_inv_id]
  let τ : ∀ i, (A i).carrier ⊞ (B i).carrier ≅
      K.complex.X (i + 1) ⊞ L.complex.X i :=
    fun i => biprod.mapIso (K.termIso (i + 1)) (L.termIso i)
  let hrel : ∀ i : ℤ, (ComplexShape.up ℤ).Rel i (i + 1) := fun i => rfl
  let Cbig := CochainComplex.mappingCone f.complexMap
  let XIsoBig : ∀ i, Cbig.X i ≅ K.complex.X (i + 1) ⊞ L.complex.X i := fun i =>
    { hom := biprod.lift
        (HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))
        (HomologicalComplex.homotopyCofiber.sndX f.complexMap i)
      inv := biprod.desc
        (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
        (HomologicalComplex.homotopyCofiber.inrX f.complexMap i)
      hom_inv_id := by
        have hlift := CategoryTheory.Limits.biprod.lift_desc
          (X := K.complex.X (i + 1)) (Y := L.complex.X i)
          (T := Cbig.X i) (U := Cbig.X i)
          (f := HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))
          (g := HomologicalComplex.homotopyCofiber.sndX f.complexMap i)
          (h := HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
          (i := HomologicalComplex.homotopyCofiber.inrX f.complexMap i)
        exact hlift.trans
          (HomologicalComplex.homotopyCofiber.fstX_inlX_add_sndX_inrX
            f.complexMap i (i + 1) (hrel i))
      inv_hom_id := by
        apply biprod.hom_ext
        · calc
            (biprod.desc
                (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                (HomologicalComplex.homotopyCofiber.inrX f.complexMap i) ≫
              biprod.lift
                (HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))
                (HomologicalComplex.homotopyCofiber.sndX f.complexMap i)) ≫ biprod.fst
                = biprod.desc
                    (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                    (HomologicalComplex.homotopyCofiber.inrX f.complexMap i) ≫
                  (biprod.lift
                    (HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))
                    (HomologicalComplex.homotopyCofiber.sndX f.complexMap i) ≫
                    biprod.fst) := by
                  simp only [Category.assoc]
            _ = biprod.desc
                    (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                    (HomologicalComplex.homotopyCofiber.inrX f.complexMap i) ≫
                  HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i) := by
                  rw [biprod.lift_fst]
            _ = biprod.fst := by
                  apply biprod.hom_ext'
                  · rw [(Category.assoc biprod.inl
                      (biprod.desc
                        (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                        (HomologicalComplex.homotopyCofiber.inrX f.complexMap i))
                      (HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))).symm]
                    rw [biprod.inl_desc
                      (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                      (HomologicalComplex.homotopyCofiber.inrX f.complexMap i)]
                    rw [HomologicalComplex.homotopyCofiber.inlX_fstX, biprod.inl_fst]
                  · rw [(Category.assoc biprod.inr
                      (biprod.desc
                        (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                        (HomologicalComplex.homotopyCofiber.inrX f.complexMap i))
                      (HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))).symm]
                    rw [biprod.inr_desc
                      (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                      (HomologicalComplex.homotopyCofiber.inrX f.complexMap i)]
                    rw [HomologicalComplex.homotopyCofiber.inrX_fstX, biprod.inr_fst]
            _ = 𝟙 (K.complex.X (i + 1) ⊞ L.complex.X i) ≫ biprod.fst := by
                  rw [Category.id_comp]
        · calc
            (biprod.desc
                (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                (HomologicalComplex.homotopyCofiber.inrX f.complexMap i) ≫
              biprod.lift
                (HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))
                (HomologicalComplex.homotopyCofiber.sndX f.complexMap i)) ≫ biprod.snd
                = biprod.desc
                    (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                    (HomologicalComplex.homotopyCofiber.inrX f.complexMap i) ≫
                  (biprod.lift
                    (HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))
                    (HomologicalComplex.homotopyCofiber.sndX f.complexMap i) ≫
                    biprod.snd) := by
                  simp only [Category.assoc]
            _ = biprod.desc
                    (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                    (HomologicalComplex.homotopyCofiber.inrX f.complexMap i) ≫
                  HomologicalComplex.homotopyCofiber.sndX f.complexMap i := by
                  rw [biprod.lift_snd]
            _ = biprod.snd := by
                  apply biprod.hom_ext'
                  · rw [(Category.assoc biprod.inl
                      (biprod.desc
                        (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                        (HomologicalComplex.homotopyCofiber.inrX f.complexMap i))
                      (HomologicalComplex.homotopyCofiber.sndX f.complexMap i)).symm]
                    rw [biprod.inl_desc
                      (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                      (HomologicalComplex.homotopyCofiber.inrX f.complexMap i)]
                    rw [HomologicalComplex.homotopyCofiber.inlX_sndX, biprod.inl_snd]
                  · rw [(Category.assoc biprod.inr
                      (biprod.desc
                        (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                        (HomologicalComplex.homotopyCofiber.inrX f.complexMap i))
                      (HomologicalComplex.homotopyCofiber.sndX f.complexMap i)).symm]
                    rw [biprod.inr_desc
                      (HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i))
                      (HomologicalComplex.homotopyCofiber.inrX f.complexMap i)]
                    rw [HomologicalComplex.homotopyCofiber.inrX_sndX, biprod.inr_snd]
            _ = 𝟙 (K.complex.X (i + 1) ⊞ L.complex.X i) ≫ biprod.snd := by
                  rw [Category.id_comp] }
  have hXIsoBig_hom_fst : ∀ i, (XIsoBig i).hom ≫ biprod.fst =
      HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i) := by
    intro i
    exact biprod.lift_fst _ _
  have hXIsoBig_hom_snd : ∀ i, (XIsoBig i).hom ≫ biprod.snd =
      HomologicalComplex.homotopyCofiber.sndX f.complexMap i := by
    intro i
    exact biprod.lift_snd _ _
  have hXIsoBig_inv_inl : ∀ i, biprod.inl ≫ (XIsoBig i).inv =
      HomologicalComplex.homotopyCofiber.inlX f.complexMap (i + 1) i (hrel i) := by
    intro i
    exact biprod.inl_desc _ _
  have hXIsoBig_inv_inr : ∀ i, biprod.inr ≫ (XIsoBig i).inv =
      HomologicalComplex.homotopyCofiber.inrX f.complexMap i := by
    intro i
    exact biprod.inr_desc _ _
  have hXIsoBig_inv_fst : ∀ i, (XIsoBig i).inv ≫
      HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i) = biprod.fst := by
    intro i
    apply biprod.hom_ext'
    · rw [(Category.assoc biprod.inl (XIsoBig i).inv
        (HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))).symm]
      rw [hXIsoBig_inv_inl i, biprod.inl_fst]
      exact HomologicalComplex.homotopyCofiber.inlX_fstX f.complexMap (i + 1) i (hrel i)
    · rw [(Category.assoc biprod.inr (XIsoBig i).inv
        (HomologicalComplex.homotopyCofiber.fstX f.complexMap i (i + 1) (hrel i))).symm]
      rw [hXIsoBig_inv_inr i, biprod.inr_fst]
      exact HomologicalComplex.homotopyCofiber.inrX_fstX f.complexMap i (i + 1) (hrel i)
  have hXIsoBig_inv_snd : ∀ i, (XIsoBig i).inv ≫
      HomologicalComplex.homotopyCofiber.sndX f.complexMap i = biprod.snd := by
    intro i
    apply biprod.hom_ext'
    · rw [(Category.assoc biprod.inl (XIsoBig i).inv
        (HomologicalComplex.homotopyCofiber.sndX f.complexMap i)).symm]
      rw [hXIsoBig_inv_inl i, biprod.inl_snd]
      exact HomologicalComplex.homotopyCofiber.inlX_sndX f.complexMap (i + 1) i (hrel i)
    · rw [(Category.assoc biprod.inr (XIsoBig i).inv
        (HomologicalComplex.homotopyCofiber.sndX f.complexMap i)).symm]
      rw [hXIsoBig_inv_inr i, biprod.inr_snd]
      exact HomologicalComplex.homotopyCofiber.inrX_sndX f.complexMap i
  let tIso : ∀ i, (T i).carrier ≅ Cbig.X i :=
    fun i => β i ≪≫ τ i ≪≫ (XIsoBig i).symm
  let Csmall := CochainComplex.mappingCone
    (StackBoundedLocallyFreeComplexMap.etaleMap f)
  let ε : ∀ i, stackFiniteLocallyFree_toEtale (A i) ⊞
      stackFiniteLocallyFree_toEtale (B i) ≅
      K.etale.X (i + 1) ⊞ L.etale.X i :=
    fun i => biprod.mapIso (K.etaleIso (i + 1)) (L.etaleIso i)
  have hhom_inv : ∀ i,
      biprod.lift (stackFiniteLocallyFree_toEtaleMap (pA i))
          (stackFiniteLocallyFree_toEtaleMap (pB i)) ≫
        biprod.desc (stackFiniteLocallyFree_toEtaleMap (qA i))
          (stackFiniteLocallyFree_toEtaleMap (qB i)) =
        𝟙 (stackFiniteLocallyFree_toEtale (T i)) := by
    intro i
    rw [biprod.lift_desc]
    rw [← stackFiniteLocallyFree_toEtaleMap_comp,
      ← stackFiniteLocallyFree_toEtaleMap_comp]
    rw [← stackFiniteLocallyFree_toEtaleMap_add, hpq i,
      stackFiniteLocallyFree_toEtaleMap_id]
  have hinv_hom : ∀ i,
      biprod.desc (stackFiniteLocallyFree_toEtaleMap (qA i))
          (stackFiniteLocallyFree_toEtaleMap (qB i)) ≫
        biprod.lift (stackFiniteLocallyFree_toEtaleMap (pA i))
          (stackFiniteLocallyFree_toEtaleMap (pB i)) =
        𝟙 (stackFiniteLocallyFree_toEtale (A i) ⊞
          stackFiniteLocallyFree_toEtale (B i)) := by
    intro i
    apply biprod.hom_ext
    · calc
        (biprod.desc (stackFiniteLocallyFree_toEtaleMap (qA i))
            (stackFiniteLocallyFree_toEtaleMap (qB i)) ≫
          biprod.lift (stackFiniteLocallyFree_toEtaleMap (pA i))
            (stackFiniteLocallyFree_toEtaleMap (pB i))) ≫ biprod.fst
            = biprod.desc (stackFiniteLocallyFree_toEtaleMap (qA i))
                (stackFiniteLocallyFree_toEtaleMap (qB i)) ≫
                stackFiniteLocallyFree_toEtaleMap (pA i) := by
              simp only [Category.assoc, biprod.lift_fst]
        _ = biprod.fst := by
              apply biprod.hom_ext'
              · rw [← Category.assoc, biprod.inl_desc,
                  ← stackFiniteLocallyFree_toEtaleMap_comp, hqApA i,
                  stackFiniteLocallyFree_toEtaleMap_id]
                exact (biprod.inl_fst).symm
              · rw [← Category.assoc, biprod.inr_desc,
                  ← stackFiniteLocallyFree_toEtaleMap_comp, hqBpA i,
                  stackFiniteLocallyFree_toEtaleMap_zero]
                exact (biprod.inr_fst).symm
        _ = 𝟙 (stackFiniteLocallyFree_toEtale (A i) ⊞
              stackFiniteLocallyFree_toEtale (B i)) ≫ biprod.fst := by
              rw [Category.id_comp]
    · calc
        (biprod.desc (stackFiniteLocallyFree_toEtaleMap (qA i))
            (stackFiniteLocallyFree_toEtaleMap (qB i)) ≫
          biprod.lift (stackFiniteLocallyFree_toEtaleMap (pA i))
            (stackFiniteLocallyFree_toEtaleMap (pB i))) ≫ biprod.snd
            = biprod.desc (stackFiniteLocallyFree_toEtaleMap (qA i))
                (stackFiniteLocallyFree_toEtaleMap (qB i)) ≫
                stackFiniteLocallyFree_toEtaleMap (pB i) := by
              simp only [Category.assoc, biprod.lift_snd]
        _ = biprod.snd := by
              apply biprod.hom_ext'
              · rw [← Category.assoc, biprod.inl_desc,
                  ← stackFiniteLocallyFree_toEtaleMap_comp, hqApB i,
                  stackFiniteLocallyFree_toEtaleMap_zero]
                exact (biprod.inl_snd).symm
              · rw [← Category.assoc, biprod.inr_desc,
                  ← stackFiniteLocallyFree_toEtaleMap_comp, hqBpB i,
                  stackFiniteLocallyFree_toEtaleMap_id]
                exact (biprod.inr_snd).symm
        _ = 𝟙 (stackFiniteLocallyFree_toEtale (A i) ⊞
              stackFiniteLocallyFree_toEtale (B i)) ≫ biprod.snd := by
              rw [Category.id_comp]
  let γ : ∀ i, stackFiniteLocallyFree_toEtale (T i) ≅
      stackFiniteLocallyFree_toEtale (A i) ⊞ stackFiniteLocallyFree_toEtale (B i) :=
    fun i =>
      { hom := biprod.lift (stackFiniteLocallyFree_toEtaleMap (pA i))
          (stackFiniteLocallyFree_toEtaleMap (pB i))
        inv := biprod.desc (stackFiniteLocallyFree_toEtaleMap (qA i))
          (stackFiniteLocallyFree_toEtaleMap (qB i))
        hom_inv_id := hhom_inv i
        inv_hom_id := hinv_hom i }
  have hγ_fst : ∀ i, (γ i).hom ≫ biprod.fst =
      stackFiniteLocallyFree_toEtaleMap (pA i) := by
    intro i
    dsimp only [γ]
    rw [biprod.lift_fst]
  have hγ_snd : ∀ i, (γ i).hom ≫ biprod.snd =
      stackFiniteLocallyFree_toEtaleMap (pB i) := by
    intro i
    dsimp only [γ]
    rw [biprod.lift_snd]
  let XIsoSmall : ∀ i, Csmall.X i ≅ K.etale.X (i + 1) ⊞ L.etale.X i := fun i =>
    { hom := biprod.lift
        (HomologicalComplex.homotopyCofiber.fstX
          (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))
        (HomologicalComplex.homotopyCofiber.sndX
          (StackBoundedLocallyFreeComplexMap.etaleMap f) i)
      inv := biprod.desc
        (HomologicalComplex.homotopyCofiber.inlX
          (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
        (HomologicalComplex.homotopyCofiber.inrX
          (StackBoundedLocallyFreeComplexMap.etaleMap f) i)
      hom_inv_id := by
        have hlift := CategoryTheory.Limits.biprod.lift_desc
          (X := K.etale.X (i + 1)) (Y := L.etale.X i)
          (T := Csmall.X i) (U := Csmall.X i)
          (f := HomologicalComplex.homotopyCofiber.fstX
            (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))
          (g := HomologicalComplex.homotopyCofiber.sndX
            (StackBoundedLocallyFreeComplexMap.etaleMap f) i)
          (h := HomologicalComplex.homotopyCofiber.inlX
            (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
          (i := HomologicalComplex.homotopyCofiber.inrX
            (StackBoundedLocallyFreeComplexMap.etaleMap f) i)
        exact hlift.trans
          (HomologicalComplex.homotopyCofiber.fstX_inlX_add_sndX_inrX
            (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))
      inv_hom_id := by
        apply biprod.hom_ext
        · calc
            (biprod.desc
                (HomologicalComplex.homotopyCofiber.inlX
                  (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                (HomologicalComplex.homotopyCofiber.inrX
                  (StackBoundedLocallyFreeComplexMap.etaleMap f) i) ≫
              biprod.lift
                (HomologicalComplex.homotopyCofiber.fstX
                  (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))
                (HomologicalComplex.homotopyCofiber.sndX
                  (StackBoundedLocallyFreeComplexMap.etaleMap f) i)) ≫ biprod.fst
                = biprod.desc
                    (HomologicalComplex.homotopyCofiber.inlX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                    (HomologicalComplex.homotopyCofiber.inrX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) i) ≫
                  (biprod.lift
                    (HomologicalComplex.homotopyCofiber.fstX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))
                    (HomologicalComplex.homotopyCofiber.sndX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) i) ≫
                    biprod.fst) := by
                  simp only [Category.assoc]
            _ = biprod.desc
                    (HomologicalComplex.homotopyCofiber.inlX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                    (HomologicalComplex.homotopyCofiber.inrX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) i) ≫
                  HomologicalComplex.homotopyCofiber.fstX
                    (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i) := by
                  rw [biprod.lift_fst]
            _ = biprod.fst := by
                  apply biprod.hom_ext'
                  · rw [(Category.assoc biprod.inl
                      (biprod.desc
                        (HomologicalComplex.homotopyCofiber.inlX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                        (HomologicalComplex.homotopyCofiber.inrX (StackBoundedLocallyFreeComplexMap.etaleMap f) i))
                      (HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))).symm]
                    rw [biprod.inl_desc
                      (HomologicalComplex.homotopyCofiber.inlX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                      (HomologicalComplex.homotopyCofiber.inrX (StackBoundedLocallyFreeComplexMap.etaleMap f) i)]
                    rw [HomologicalComplex.homotopyCofiber.inlX_fstX, biprod.inl_fst]
                  · rw [(Category.assoc biprod.inr
                      (biprod.desc
                        (HomologicalComplex.homotopyCofiber.inlX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                        (HomologicalComplex.homotopyCofiber.inrX (StackBoundedLocallyFreeComplexMap.etaleMap f) i))
                      (HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))).symm]
                    rw [biprod.inr_desc
                      (HomologicalComplex.homotopyCofiber.inlX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                      (HomologicalComplex.homotopyCofiber.inrX (StackBoundedLocallyFreeComplexMap.etaleMap f) i)]
                    rw [HomologicalComplex.homotopyCofiber.inrX_fstX, biprod.inr_fst]
            _ = 𝟙 (K.etale.X (i + 1) ⊞ L.etale.X i) ≫ biprod.fst := by
                  rw [Category.id_comp]
        · calc
            (biprod.desc
                (HomologicalComplex.homotopyCofiber.inlX
                  (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                (HomologicalComplex.homotopyCofiber.inrX
                  (StackBoundedLocallyFreeComplexMap.etaleMap f) i) ≫
              biprod.lift
                (HomologicalComplex.homotopyCofiber.fstX
                  (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))
                (HomologicalComplex.homotopyCofiber.sndX
                  (StackBoundedLocallyFreeComplexMap.etaleMap f) i)) ≫ biprod.snd
                = biprod.desc
                    (HomologicalComplex.homotopyCofiber.inlX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                    (HomologicalComplex.homotopyCofiber.inrX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) i) ≫
                  (biprod.lift
                    (HomologicalComplex.homotopyCofiber.fstX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))
                    (HomologicalComplex.homotopyCofiber.sndX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) i) ≫
                    biprod.snd) := by
                  simp only [Category.assoc]
            _ = biprod.desc
                    (HomologicalComplex.homotopyCofiber.inlX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                    (HomologicalComplex.homotopyCofiber.inrX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) i) ≫
                  HomologicalComplex.homotopyCofiber.sndX
                    (StackBoundedLocallyFreeComplexMap.etaleMap f) i := by
                  rw [biprod.lift_snd]
            _ = biprod.snd := by
                  apply biprod.hom_ext'
                  · rw [(Category.assoc biprod.inl
                      (biprod.desc
                        (HomologicalComplex.homotopyCofiber.inlX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                        (HomologicalComplex.homotopyCofiber.inrX (StackBoundedLocallyFreeComplexMap.etaleMap f) i))
                      (HomologicalComplex.homotopyCofiber.sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) i)).symm]
                    rw [biprod.inl_desc
                      (HomologicalComplex.homotopyCofiber.inlX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                      (HomologicalComplex.homotopyCofiber.inrX (StackBoundedLocallyFreeComplexMap.etaleMap f) i)]
                    rw [HomologicalComplex.homotopyCofiber.inlX_sndX, biprod.inl_snd]
                  · rw [(Category.assoc biprod.inr
                      (biprod.desc
                        (HomologicalComplex.homotopyCofiber.inlX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                        (HomologicalComplex.homotopyCofiber.inrX (StackBoundedLocallyFreeComplexMap.etaleMap f) i))
                      (HomologicalComplex.homotopyCofiber.sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) i)).symm]
                    rw [biprod.inr_desc
                      (HomologicalComplex.homotopyCofiber.inlX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i))
                      (HomologicalComplex.homotopyCofiber.inrX (StackBoundedLocallyFreeComplexMap.etaleMap f) i)]
                    rw [HomologicalComplex.homotopyCofiber.inrX_sndX, biprod.inr_snd]
            _ = 𝟙 (K.etale.X (i + 1) ⊞ L.etale.X i) ≫ biprod.snd := by
                  rw [Category.id_comp] }
  have hXIsoSmall_hom_fst : ∀ i, (XIsoSmall i).hom ≫ biprod.fst =
      HomologicalComplex.homotopyCofiber.fstX
        (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i) := by
    intro i
    exact biprod.lift_fst _ _
  have hXIsoSmall_hom_snd : ∀ i, (XIsoSmall i).hom ≫ biprod.snd =
      HomologicalComplex.homotopyCofiber.sndX
        (StackBoundedLocallyFreeComplexMap.etaleMap f) i := by
    intro i
    exact biprod.lift_snd _ _
  have hXIsoSmall_inv_inl : ∀ i, biprod.inl ≫ (XIsoSmall i).inv =
      HomologicalComplex.homotopyCofiber.inlX
        (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i) := by
    intro i
    exact biprod.inl_desc _ _
  have hXIsoSmall_inv_inr : ∀ i, biprod.inr ≫ (XIsoSmall i).inv =
      HomologicalComplex.homotopyCofiber.inrX
        (StackBoundedLocallyFreeComplexMap.etaleMap f) i := by
    intro i
    exact biprod.inr_desc _ _
  have hXIsoSmall_inv_fst : ∀ i, (XIsoSmall i).inv ≫
      HomologicalComplex.homotopyCofiber.fstX
        (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i) =
        biprod.fst := by
    intro i
    apply biprod.hom_ext'
    · rw [(Category.assoc biprod.inl (XIsoSmall i).inv
        (HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))).symm]
      rw [hXIsoSmall_inv_inl i, biprod.inl_fst]
      exact HomologicalComplex.homotopyCofiber.inlX_fstX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i)
    · rw [(Category.assoc biprod.inr (XIsoSmall i).inv
        (HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i))).symm]
      rw [hXIsoSmall_inv_inr i, biprod.inr_fst]
      exact HomologicalComplex.homotopyCofiber.inrX_fstX (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) (hrel i)
  have hXIsoSmall_inv_snd : ∀ i, (XIsoSmall i).inv ≫
      HomologicalComplex.homotopyCofiber.sndX
        (StackBoundedLocallyFreeComplexMap.etaleMap f) i = biprod.snd := by
    intro i
    apply biprod.hom_ext'
    · rw [(Category.assoc biprod.inl (XIsoSmall i).inv
        (HomologicalComplex.homotopyCofiber.sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) i)).symm]
      rw [hXIsoSmall_inv_inl i, biprod.inl_snd]
      exact HomologicalComplex.homotopyCofiber.inlX_sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1) i (hrel i)
    · rw [(Category.assoc biprod.inr (XIsoSmall i).inv
        (HomologicalComplex.homotopyCofiber.sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) i)).symm]
      rw [hXIsoSmall_inv_inr i, biprod.inr_snd]
      exact HomologicalComplex.homotopyCofiber.inrX_sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) i
  let eIso : ∀ i, stackFiniteLocallyFree_toEtale (T i) ≅ Csmall.X i :=
    fun i => γ i ≪≫ ε i ≪≫ (XIsoSmall i).symm
  refine
    { lower := min (K.lower - 1) L.lower
      upper := max K.upper L.upper
      complex := Cbig
      ge := ?_
      le := ?_
      term := T
      termIso := tIso
      etale := Csmall
      etaleIso := eIso
      differential := ?_ }
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    constructor
    · haveI : K.complex.IsStrictlyGE K.lower := K.ge
      exact K.complex.isZero_of_isStrictlyGE K.lower (i + 1) (by omega)
    · haveI : L.complex.IsStrictlyGE L.lower := L.ge
      exact L.complex.isZero_of_isStrictlyGE L.lower i (by omega)
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    constructor
    · haveI : K.complex.IsStrictlyLE K.upper := K.le
      exact K.complex.isZero_of_isStrictlyLE K.upper (i + 1) (by omega)
    · haveI : L.complex.IsStrictlyLE L.upper := L.le
      exact L.complex.isZero_of_isStrictlyLE L.upper i (by omega)
  · intro i j
    by_cases hij : j = i + 1
    · subst j
      let Mbig := (XIsoBig i).inv ≫ Cbig.d i (i + 1) ≫ (XIsoBig (i + 1)).hom
      let Msmall := (XIsoSmall i).inv ≫ Csmall.d i (i + 1) ≫
        (XIsoSmall (i + 1)).hom
      let Kd : (A i).carrier ⟶ (A (i + 1)).carrier :=
        (K.termIso (i + 1)).hom ≫ K.complex.d (i + 1) (i + 1 + 1) ≫
          (K.termIso (i + 1 + 1)).inv
      let Ld : (B i).carrier ⟶ (B (i + 1)).carrier :=
        (L.termIso i).hom ≫ L.complex.d i (i + 1) ≫
          (L.termIso (i + 1)).inv
      let φc : (A i).carrier ⟶ (B (i + 1)).carrier :=
        (K.termIso (i + 1)).hom ≫ f.complexMap.f (i + 1) ≫
          (L.termIso (i + 1)).inv
      have hd_big : Cbig.d i (i + 1) =
          HomologicalComplex.homotopyCofiber.d f.complexMap i (i + 1) := rfl
      have hMbig_fst : Mbig ≫ biprod.fst =
          -(biprod.fst ≫ K.complex.d (i + 1) (i + 1 + 1)) := by
        dsimp only [Mbig]
        simp only [Category.assoc]
        rw [hXIsoBig_hom_fst (i + 1), hd_big]
        have hd_fst := HomologicalComplex.homotopyCofiber.d_fstX
          (φ := f.complexMap) (c := ComplexShape.up ℤ)
          (i := i) (j := i + 1) (k := i + 1 + 1)
          (hij := hrel i) (hjk := hrel (i + 1))
        calc
          (XIsoBig i).inv ≫
              (HomologicalComplex.homotopyCofiber.d f.complexMap i (i + 1) ≫
                HomologicalComplex.homotopyCofiber.fstX f.complexMap
                  (i + 1) (i + 1 + 1) (hrel (i + 1)))
              = (XIsoBig i).inv ≫
                  (-(HomologicalComplex.homotopyCofiber.fstX f.complexMap
                    i (i + 1) (hrel i) ≫
                    K.complex.d (i + 1) (i + 1 + 1))) := by
                    exact congrArg (fun m => (XIsoBig i).inv ≫ m) hd_fst
          _ = -(biprod.fst ≫ K.complex.d (i + 1) (i + 1 + 1)) := by
                calc
                  (XIsoBig i).inv ≫
                      (-(HomologicalComplex.homotopyCofiber.fstX f.complexMap
                        i (i + 1) (hrel i) ≫
                        K.complex.d (i + 1) (i + 1 + 1)))
                      = -((XIsoBig i).inv ≫
                          (HomologicalComplex.homotopyCofiber.fstX f.complexMap
                            i (i + 1) (hrel i) ≫
                            K.complex.d (i + 1) (i + 1 + 1))) :=
                        Preadditive.comp_neg _ _
                  _ = -(biprod.fst ≫ K.complex.d (i + 1) (i + 1 + 1)) := by
                        exact congrArg Neg.neg
                          (grrCompProjection (XIsoBig i).inv
                            (HomologicalComplex.homotopyCofiber.fstX f.complexMap
                              i (i + 1) (hrel i))
                            biprod.fst (hXIsoBig_inv_fst i)
                            (K.complex.d (i + 1) (i + 1 + 1)))
      have hMbig_snd : Mbig ≫ biprod.snd =
          biprod.fst ≫ f.complexMap.f (i + 1) +
            biprod.snd ≫ L.complex.d i (i + 1) := by
        dsimp only [Mbig]
        simp only [Category.assoc]
        rw [hXIsoBig_hom_snd (i + 1), hd_big]
        have hd_snd := HomologicalComplex.homotopyCofiber.d_sndX
          (φ := f.complexMap) (c := ComplexShape.up ℤ)
          (i := i) (j := i + 1) (hrel i)
        calc
          (XIsoBig i).inv ≫
              (HomologicalComplex.homotopyCofiber.d f.complexMap i (i + 1) ≫
                HomologicalComplex.homotopyCofiber.sndX f.complexMap (i + 1))
              = (XIsoBig i).inv ≫
                  (HomologicalComplex.homotopyCofiber.fstX f.complexMap
                      i (i + 1) (hrel i) ≫ f.complexMap.f (i + 1) +
                    HomologicalComplex.homotopyCofiber.sndX f.complexMap i ≫
                      L.complex.d i (i + 1)) := by
                    exact congrArg (fun m => (XIsoBig i).inv ≫ m) hd_snd
          _ = biprod.fst ≫ f.complexMap.f (i + 1) +
                biprod.snd ≫ L.complex.d i (i + 1) := by
                have h1 : (XIsoBig i).inv ≫
                    (HomologicalComplex.homotopyCofiber.fstX f.complexMap
                      i (i + 1) (hrel i) ≫ f.complexMap.f (i + 1)) =
                    biprod.fst ≫ f.complexMap.f (i + 1) := by
                  exact grrCompProjection (XIsoBig i).inv
                    (HomologicalComplex.homotopyCofiber.fstX f.complexMap
                      i (i + 1) (hrel i))
                    biprod.fst (hXIsoBig_inv_fst i)
                    (f.complexMap.f (i + 1))
                have h2 : (XIsoBig i).inv ≫
                    (HomologicalComplex.homotopyCofiber.sndX f.complexMap i ≫
                      L.complex.d i (i + 1)) =
                    biprod.snd ≫ L.complex.d i (i + 1) := by
                  exact grrCompProjection (XIsoBig i).inv
                    (HomologicalComplex.homotopyCofiber.sndX f.complexMap i)
                    biprod.snd (hXIsoBig_inv_snd i)
                    (L.complex.d i (i + 1))
                calc
                  (XIsoBig i).inv ≫
                      (HomologicalComplex.homotopyCofiber.fstX f.complexMap
                          i (i + 1) (hrel i) ≫ f.complexMap.f (i + 1) +
                        HomologicalComplex.homotopyCofiber.sndX f.complexMap i ≫
                          L.complex.d i (i + 1))
                      = (XIsoBig i).inv ≫
                          (HomologicalComplex.homotopyCofiber.fstX f.complexMap
                            i (i + 1) (hrel i) ≫ f.complexMap.f (i + 1)) +
                        (XIsoBig i).inv ≫
                          (HomologicalComplex.homotopyCofiber.sndX f.complexMap i ≫
                            L.complex.d i (i + 1)) :=
                        Preadditive.comp_add _ _ _ (XIsoBig i).inv _ _
                  _ = biprod.fst ≫ f.complexMap.f (i + 1) +
                        biprod.snd ≫ L.complex.d i (i + 1) := by
                        rw [h1, h2]
      have hd_small : Csmall.d i (i + 1) =
          HomologicalComplex.homotopyCofiber.d
            (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) := rfl
      have hMsmall_fst : Msmall ≫ biprod.fst =
          -(biprod.fst ≫ K.etale.d (i + 1) (i + 1 + 1)) := by
        dsimp only [Msmall]
        simp only [Category.assoc]
        rw [hXIsoSmall_hom_fst (i + 1), hd_small]
        have hd_fst := HomologicalComplex.homotopyCofiber.d_fstX
          (φ := (StackBoundedLocallyFreeComplexMap.etaleMap f)) (c := ComplexShape.up ℤ)
          (i := i) (j := i + 1) (k := i + 1 + 1)
          (hij := hrel i) (hjk := hrel (i + 1))
        calc
          (XIsoSmall i).inv ≫
              (HomologicalComplex.homotopyCofiber.d (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) ≫
                HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f)
                  (i + 1) (i + 1 + 1) (hrel (i + 1)))
              = (XIsoSmall i).inv ≫
                  (-(HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f)
                    i (i + 1) (hrel i) ≫
                    K.etale.d (i + 1) (i + 1 + 1))) := by
                    exact congrArg (fun m => (XIsoSmall i).inv ≫ m) hd_fst
          _ = -(biprod.fst ≫ K.etale.d (i + 1) (i + 1 + 1)) := by
                calc
                  (XIsoSmall i).inv ≫
                      (-(HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f)
                        i (i + 1) (hrel i) ≫
                        K.etale.d (i + 1) (i + 1 + 1)))
                      = -((XIsoSmall i).inv ≫
                          (HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f)
                            i (i + 1) (hrel i) ≫
                            K.etale.d (i + 1) (i + 1 + 1))) :=
                        Preadditive.comp_neg _ _
                  _ = -(biprod.fst ≫ K.etale.d (i + 1) (i + 1 + 1)) := by
                        exact congrArg Neg.neg
                          (grrCompProjection (XIsoSmall i).inv
                            (HomologicalComplex.homotopyCofiber.fstX
                              (StackBoundedLocallyFreeComplexMap.etaleMap f)
                              i (i + 1) (hrel i))
                            biprod.fst (hXIsoSmall_inv_fst i)
                            (K.etale.d (i + 1) (i + 1 + 1)))
      have hMsmall_snd : Msmall ≫ biprod.snd =
          biprod.fst ≫ ((StackBoundedLocallyFreeComplexMap.etaleMap f)).f (i + 1) + biprod.snd ≫ L.etale.d i (i + 1) := by
        dsimp only [Msmall]
        simp only [Category.assoc]
        rw [hXIsoSmall_hom_snd (i + 1), hd_small]
        have hd_snd := HomologicalComplex.homotopyCofiber.d_sndX
          (φ := (StackBoundedLocallyFreeComplexMap.etaleMap f)) (c := ComplexShape.up ℤ)
          (i := i) (j := i + 1) (hrel i)
        calc
          (XIsoSmall i).inv ≫
              (HomologicalComplex.homotopyCofiber.d (StackBoundedLocallyFreeComplexMap.etaleMap f) i (i + 1) ≫
                HomologicalComplex.homotopyCofiber.sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) (i + 1))
              = (XIsoSmall i).inv ≫
                  (HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f)
                      i (i + 1) (hrel i) ≫ ((StackBoundedLocallyFreeComplexMap.etaleMap f)).f (i + 1) +
                    HomologicalComplex.homotopyCofiber.sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) i ≫
                      L.etale.d i (i + 1)) := by
                    exact congrArg (fun m => (XIsoSmall i).inv ≫ m) hd_snd
          _ = biprod.fst ≫ ((StackBoundedLocallyFreeComplexMap.etaleMap f)).f (i + 1) +
                biprod.snd ≫ L.etale.d i (i + 1) := by
                have h1 : (XIsoSmall i).inv ≫
                    (HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f)
                      i (i + 1) (hrel i) ≫ ((StackBoundedLocallyFreeComplexMap.etaleMap f)).f (i + 1)) =
                    biprod.fst ≫ ((StackBoundedLocallyFreeComplexMap.etaleMap f)).f (i + 1) := by
                  exact grrCompProjection (XIsoSmall i).inv
                    (HomologicalComplex.homotopyCofiber.fstX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f)
                      i (i + 1) (hrel i))
                    biprod.fst (hXIsoSmall_inv_fst i)
                    (((StackBoundedLocallyFreeComplexMap.etaleMap f)).f (i + 1))
                have h2 : (XIsoSmall i).inv ≫
                    (HomologicalComplex.homotopyCofiber.sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) i ≫
                      L.etale.d i (i + 1)) =
                    biprod.snd ≫ L.etale.d i (i + 1) := by
                  exact grrCompProjection (XIsoSmall i).inv
                    (HomologicalComplex.homotopyCofiber.sndX
                      (StackBoundedLocallyFreeComplexMap.etaleMap f) i)
                    biprod.snd (hXIsoSmall_inv_snd i)
                    (L.etale.d i (i + 1))
                calc
                  (XIsoSmall i).inv ≫
                      (HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f)
                          i (i + 1) (hrel i) ≫ ((StackBoundedLocallyFreeComplexMap.etaleMap f)).f (i + 1) +
                        HomologicalComplex.homotopyCofiber.sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) i ≫
                          L.etale.d i (i + 1))
                      = (XIsoSmall i).inv ≫
                          (HomologicalComplex.homotopyCofiber.fstX (StackBoundedLocallyFreeComplexMap.etaleMap f)
                            i (i + 1) (hrel i) ≫ ((StackBoundedLocallyFreeComplexMap.etaleMap f)).f (i + 1)) +
                        (XIsoSmall i).inv ≫
                          (HomologicalComplex.homotopyCofiber.sndX (StackBoundedLocallyFreeComplexMap.etaleMap f) i ≫
                            L.etale.d i (i + 1)) :=
                        Preadditive.comp_add _ _ _ (XIsoSmall i).inv _ _
                  _ = biprod.fst ≫ ((StackBoundedLocallyFreeComplexMap.etaleMap f)).f (i + 1) +
                        biprod.snd ≫ L.etale.d i (i + 1) := by
                        rw [h1, h2]
      have hτ_fst : ∀ n, (τ n).hom ≫ biprod.fst =
          biprod.fst ≫ (K.termIso (n + 1)).hom := by
        intro n
        dsimp only [τ]
        rw [biprod.mapIso_hom, biprod.map_fst]
      have hτ_snd : ∀ n, (τ n).hom ≫ biprod.snd =
          biprod.snd ≫ (L.termIso n).hom := by
        intro n
        dsimp only [τ]
        rw [biprod.mapIso_hom, biprod.map_snd]
      have hτinv_fst : ∀ n, (τ n).inv ≫ biprod.fst =
          biprod.fst ≫ (K.termIso (n + 1)).inv := by
        intro n
        dsimp only [τ]
        rw [biprod.mapIso_inv, biprod.map_fst]
      have hτinv_snd : ∀ n, (τ n).inv ≫ biprod.snd =
          biprod.snd ≫ (L.termIso n).inv := by
        intro n
        dsimp only [τ]
        rw [biprod.mapIso_inv, biprod.map_snd]
      have hε_fst : ∀ n, (ε n).hom ≫ biprod.fst =
          biprod.fst ≫ (K.etaleIso (n + 1)).hom := by
        intro n
        dsimp only [ε]
        rw [biprod.mapIso_hom, biprod.map_fst]
      have hε_snd : ∀ n, (ε n).hom ≫ biprod.snd =
          biprod.snd ≫ (L.etaleIso n).hom := by
        intro n
        dsimp only [ε]
        rw [biprod.mapIso_hom, biprod.map_snd]
      have hεinv_fst : ∀ n, (ε n).inv ≫ biprod.fst =
          biprod.fst ≫ (K.etaleIso (n + 1)).inv := by
        intro n
        dsimp only [ε]
        rw [biprod.mapIso_inv, biprod.map_fst]
      have hεinv_snd : ∀ n, (ε n).inv ≫ biprod.snd =
          biprod.snd ≫ (L.etaleIso n).inv := by
        intro n
        dsimp only [ε]
        rw [biprod.mapIso_inv, biprod.map_snd]
      let conj := (tIso i).hom ≫ Cbig.d i (i + 1) ≫ (tIso (i + 1)).inv
      have hmap_neg : ∀ {M N : StackFiniteLocallyFreeModule X}
          (δ : M.carrier ⟶ N.carrier),
          stackFiniteLocallyFree_toEtaleMap (-δ) =
            - stackFiniteLocallyFree_toEtaleMap δ := by
        intro M N δ
        have h0 := stackFiniteLocallyFree_toEtaleMap_add δ (-δ)
        rw [add_neg_cancel, stackFiniteLocallyFree_toEtaleMap_zero] at h0
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact h0.symm
      have hφet : (K.etaleIso (i + 1)).hom ≫
            (StackBoundedLocallyFreeComplexMap.etaleMap f).f (i + 1) ≫
            (L.etaleIso (i + 1)).inv =
          stackFiniteLocallyFree_toEtaleMap φc := by
        rw [StackBoundedLocallyFreeComplexMap.etaleMap_f]
        dsimp only [φc]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
          Category.comp_id]
      have hKdEq : (K.etaleIso (i + 1)).hom ≫
            K.etale.d (i + 1) (i + 1 + 1) ≫ (K.etaleIso (i + 1 + 1)).inv =
          stackFiniteLocallyFree_toEtaleMap Kd := by
        have h := K.differential (i + 1) (i + 1 + 1)
        dsimp only [Kd]
        rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hLdEq : (L.etaleIso i).hom ≫
            L.etale.d i (i + 1) ≫ (L.etaleIso (i + 1)).inv =
          stackFiniteLocallyFree_toEtaleMap Ld := by
        have h := L.differential i (i + 1)
        dsimp only [Ld]
        rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hconj_def : conj =
          (β i).hom ≫ (τ i).hom ≫ Mbig ≫ (τ (i + 1)).inv ≫ (β (i + 1)).inv := by
        dsimp only [conj, tIso, Mbig]
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Category.assoc]
      have hconj_pA : conj ≫ pA (i + 1) = -(pA i ≫ Kd) := by
        rw [hconj_def]
        dsimp only [pA]
        simp only [Category.assoc]
        rw [Iso.inv_hom_id_assoc, hτinv_fst (i + 1)]
        have hMbf : Mbig ≫ (biprod.fst ≫ (K.termIso (i + 1 + 1)).inv) =
            -(biprod.fst ≫ (K.complex.d (i + 1) (i + 1 + 1) ≫
              (K.termIso (i + 1 + 1)).inv)) := by
          rw [grrCompProjection Mbig biprod.fst
            (-(biprod.fst ≫ K.complex.d (i + 1) (i + 1 + 1))) hMbig_fst
            ((K.termIso (i + 1 + 1)).inv)]
          rw [Preadditive.neg_comp]
          simp only [Category.assoc]
        rw [hMbf]
        rw [Preadditive.comp_neg, Preadditive.comp_neg]
        congr 1
        have hτA : (τ i).hom ≫
            (biprod.fst ≫ (K.complex.d (i + 1) (i + 1 + 1) ≫
              (K.termIso (i + 1 + 1)).inv)) =
            biprod.fst ≫ ((K.termIso (i + 1)).hom ≫
              K.complex.d (i + 1) (i + 1 + 1) ≫
              (K.termIso (i + 1 + 1)).inv) := by
          rw [← Category.assoc, hτ_fst i]
          simp only [Category.assoc]
        rw [hτA]
      have hconj_pB : conj ≫ pB (i + 1) = pA i ≫ φc + pB i ≫ Ld := by
        rw [hconj_def]
        dsimp only [pB]
        simp only [Category.assoc]
        rw [Iso.inv_hom_id_assoc, hτinv_snd (i + 1)]
        have hMbs : Mbig ≫ (biprod.snd ≫ (L.termIso (i + 1)).inv) =
            (biprod.fst ≫ f.complexMap.f (i + 1)) ≫
              (L.termIso (i + 1)).inv +
            (biprod.snd ≫ L.complex.d i (i + 1)) ≫
              (L.termIso (i + 1)).inv := by
          rw [grrCompProjection Mbig biprod.snd
            (biprod.fst ≫ f.complexMap.f (i + 1) +
              biprod.snd ≫ L.complex.d i (i + 1)) hMbig_snd
            ((L.termIso (i + 1)).inv)]
          rw [Preadditive.add_comp]
        rw [hMbs]
        simp only [Category.assoc]
        rw [Preadditive.comp_add, Preadditive.comp_add]
        congr 1
        · have hτA : (τ i).hom ≫
              (biprod.fst ≫ (f.complexMap.f (i + 1) ≫
                (L.termIso (i + 1)).inv)) =
              biprod.fst ≫ ((K.termIso (i + 1)).hom ≫
                f.complexMap.f (i + 1) ≫ (L.termIso (i + 1)).inv) := by
            rw [← Category.assoc, hτ_fst i]
            simp only [Category.assoc]
          rw [hτA]
          dsimp only [pA, φc]
          rfl
        · have hτB : (τ i).hom ≫
              (biprod.snd ≫ (L.complex.d i (i + 1) ≫
                (L.termIso (i + 1)).inv)) =
              biprod.snd ≫ ((L.termIso i).hom ≫
                L.complex.d i (i + 1) ≫ (L.termIso (i + 1)).inv) := by
            rw [← Category.assoc, hτ_snd i]
            simp only [Category.assoc]
          rw [hτB]
      have hconj_decomp : conj =
          (-(pA i ≫ Kd)) ≫ qA (i + 1) +
            (pA i ≫ φc + pB i ≫ Ld) ≫ qB (i + 1) := by
        calc
          conj = conj ≫ (pA (i + 1) ≫ qA (i + 1) +
              pB (i + 1) ≫ qB (i + 1)) := by
                rw [hpq (i + 1), Category.comp_id]
          _ = (conj ≫ pA (i + 1)) ≫ qA (i + 1) +
              (conj ≫ pB (i + 1)) ≫ qB (i + 1) := by
                rw [Preadditive.comp_add]
                simp only [Category.assoc]
          _ = (-(pA i ≫ Kd)) ≫ qA (i + 1) +
              (pA i ≫ φc + pB i ≫ Ld) ≫ qB (i + 1) := by
                rw [hconj_pA, hconj_pB]
      have hcancel : (γ i).hom ≫ (ε i).hom ≫ Msmall ≫ (ε (i + 1)).inv =
          stackFiniteLocallyFree_toEtaleMap conj ≫ (γ (i + 1)).hom := by
        apply biprod.hom_ext
        · have hL : ((γ i).hom ≫ (ε i).hom ≫ Msmall ≫ (ε (i + 1)).inv) ≫
              biprod.fst = - stackFiniteLocallyFree_toEtaleMap (pA i ≫ Kd) := by
            calc
              ((γ i).hom ≫ (ε i).hom ≫ Msmall ≫ (ε (i + 1)).inv) ≫ biprod.fst
                  = (γ i).hom ≫ (ε i).hom ≫ Msmall ≫
                      ((ε (i + 1)).inv ≫ biprod.fst) := by
                    simp only [Category.assoc]
              _ = (γ i).hom ≫ (ε i).hom ≫ Msmall ≫
                    (biprod.fst ≫ (K.etaleIso (i + 1 + 1)).inv) := by
                    rw [hεinv_fst (i + 1)]
              _ = ((γ i).hom ≫ (ε i).hom ≫ Msmall) ≫ biprod.fst ≫
                    (K.etaleIso (i + 1 + 1)).inv := by
                    simp only [Category.assoc]
              _ = ((γ i).hom ≫ (ε i).hom) ≫ (Msmall ≫ biprod.fst) ≫
                    (K.etaleIso (i + 1 + 1)).inv := by
                    simp only [Category.assoc]
              _ = ((γ i).hom ≫ (ε i).hom) ≫
                    (-(biprod.fst ≫ K.etale.d (i + 1) (i + 1 + 1))) ≫
                    (K.etaleIso (i + 1 + 1)).inv := by
                    rw [hMsmall_fst]
              _ = -(((γ i).hom ≫ (ε i).hom ≫ biprod.fst) ≫
                    K.etale.d (i + 1) (i + 1 + 1) ≫
                    (K.etaleIso (i + 1 + 1)).inv) := by
                    simp only [Preadditive.comp_neg, Preadditive.neg_comp,
                      Category.assoc]
              _ = -(((γ i).hom ≫
                    (biprod.fst ≫ (K.etaleIso (i + 1)).hom)) ≫
                    K.etale.d (i + 1) (i + 1 + 1) ≫
                    (K.etaleIso (i + 1 + 1)).inv) := by
                    congr 1
                    rw [hε_fst i]
              _ = -((γ i).hom ≫ biprod.fst ≫
                    (K.etaleIso (i + 1)).hom ≫
                    K.etale.d (i + 1) (i + 1 + 1) ≫
                    (K.etaleIso (i + 1 + 1)).inv) := by
                    congr 1
              _ = -(stackFiniteLocallyFree_toEtaleMap (pA i) ≫
                    (K.etaleIso (i + 1)).hom ≫
                    K.etale.d (i + 1) (i + 1 + 1) ≫
                    (K.etaleIso (i + 1 + 1)).inv) := by
                    rw [grrCompProjection (γ i).hom biprod.fst
                      (stackFiniteLocallyFree_toEtaleMap (pA i)) (hγ_fst i)
                      ((K.etaleIso (i + 1)).hom ≫
                        K.etale.d (i + 1) (i + 1 + 1) ≫
                        (K.etaleIso (i + 1 + 1)).inv)]
              _ = -(stackFiniteLocallyFree_toEtaleMap (pA i) ≫
                    stackFiniteLocallyFree_toEtaleMap Kd) := by
                    rw [hKdEq]
              _ = -stackFiniteLocallyFree_toEtaleMap (pA i ≫ Kd) := by
                    rw [← stackFiniteLocallyFree_toEtaleMap_comp]
          have hR : (stackFiniteLocallyFree_toEtaleMap conj ≫
                (γ (i + 1)).hom) ≫ biprod.fst =
              - stackFiniteLocallyFree_toEtaleMap (pA i ≫ Kd) := by
            calc
              (stackFiniteLocallyFree_toEtaleMap conj ≫ (γ (i + 1)).hom) ≫
                  biprod.fst
                  = stackFiniteLocallyFree_toEtaleMap conj ≫
                      ((γ (i + 1)).hom ≫ biprod.fst) := by
                    simp only [Category.assoc]
              _ = stackFiniteLocallyFree_toEtaleMap conj ≫
                    stackFiniteLocallyFree_toEtaleMap (pA (i + 1)) := by
                    rw [hγ_fst (i + 1)]
              _ = stackFiniteLocallyFree_toEtaleMap (conj ≫ pA (i + 1)) := by
                    rw [stackFiniteLocallyFree_toEtaleMap_comp]
              _ = stackFiniteLocallyFree_toEtaleMap (-(pA i ≫ Kd)) := by
                    rw [hconj_pA]
              _ = - stackFiniteLocallyFree_toEtaleMap (pA i ≫ Kd) := by
                    rw [hmap_neg]
          rw [hL, hR]
        · have hL : ((γ i).hom ≫ (ε i).hom ≫ Msmall ≫ (ε (i + 1)).inv) ≫
              biprod.snd =
              stackFiniteLocallyFree_toEtaleMap (pA i ≫ φc) +
                stackFiniteLocallyFree_toEtaleMap (pB i ≫ Ld) := by
            calc
              ((γ i).hom ≫ (ε i).hom ≫ Msmall ≫ (ε (i + 1)).inv) ≫ biprod.snd
                  = (γ i).hom ≫ (ε i).hom ≫ Msmall ≫
                      ((ε (i + 1)).inv ≫ biprod.snd) := by
                    simp only [Category.assoc]
              _ = (γ i).hom ≫ (ε i).hom ≫ Msmall ≫
                    (biprod.snd ≫ (L.etaleIso (i + 1)).inv) := by
                    rw [hεinv_snd (i + 1)]
              _ = ((γ i).hom ≫ (ε i).hom) ≫ (Msmall ≫ biprod.snd) ≫
                    (L.etaleIso (i + 1)).inv := by
                    simp only [Category.assoc]
              _ = ((γ i).hom ≫ (ε i).hom) ≫
                    ((biprod.fst ≫
                      (StackBoundedLocallyFreeComplexMap.etaleMap f).f (i + 1) +
                    biprod.snd ≫ L.etale.d i (i + 1)) ≫
                      (L.etaleIso (i + 1)).inv) := by
                    rw [hMsmall_snd]
              _ = (((γ i).hom ≫ (ε i).hom) ≫
                    ((biprod.fst ≫
                      (StackBoundedLocallyFreeComplexMap.etaleMap f).f (i + 1)) ≫
                      (L.etaleIso (i + 1)).inv)) +
                  (((γ i).hom ≫ (ε i).hom) ≫
                    ((biprod.snd ≫ L.etale.d i (i + 1)) ≫
                      (L.etaleIso (i + 1)).inv)) := by
                    simp only [Preadditive.add_comp, Preadditive.comp_add,
                      Category.assoc]
              _ = (stackFiniteLocallyFree_toEtaleMap (pA i) ≫
                    stackFiniteLocallyFree_toEtaleMap φc) +
                  (stackFiniteLocallyFree_toEtaleMap (pB i) ≫
                    stackFiniteLocallyFree_toEtaleMap Ld) := by
                    congr 1
                    · calc
                        ((γ i).hom ≫ (ε i).hom) ≫
                            ((biprod.fst ≫
                              (StackBoundedLocallyFreeComplexMap.etaleMap f).f (i + 1)) ≫
                              (L.etaleIso (i + 1)).inv)
                            = ((γ i).hom ≫ ((ε i).hom ≫ biprod.fst)) ≫
                                ((StackBoundedLocallyFreeComplexMap.etaleMap f).f (i + 1) ≫
                                  (L.etaleIso (i + 1)).inv) := by
                              simp only [Category.assoc]
                        _ = ((γ i).hom ≫
                              (biprod.fst ≫ (K.etaleIso (i + 1)).hom)) ≫
                                ((StackBoundedLocallyFreeComplexMap.etaleMap f).f (i + 1) ≫
                                  (L.etaleIso (i + 1)).inv) := by
                              rw [hε_fst i]
                        _ = (γ i).hom ≫ biprod.fst ≫
                              ((K.etaleIso (i + 1)).hom ≫
                                (StackBoundedLocallyFreeComplexMap.etaleMap f).f (i + 1) ≫
                                (L.etaleIso (i + 1)).inv) := by
                              simp only [Category.assoc]
                        _ = (γ i).hom ≫ biprod.fst ≫
                              stackFiniteLocallyFree_toEtaleMap φc := by
                              rw [hφet]
                        _ = stackFiniteLocallyFree_toEtaleMap (pA i) ≫
                              stackFiniteLocallyFree_toEtaleMap φc := by
                              rw [grrCompProjection (γ i).hom biprod.fst
                                (stackFiniteLocallyFree_toEtaleMap (pA i))
                                (hγ_fst i) (stackFiniteLocallyFree_toEtaleMap φc)]
                    · calc
                        ((γ i).hom ≫ (ε i).hom) ≫
                            ((biprod.snd ≫ L.etale.d i (i + 1)) ≫
                              (L.etaleIso (i + 1)).inv)
                            = ((γ i).hom ≫ ((ε i).hom ≫ biprod.snd)) ≫
                                (L.etale.d i (i + 1) ≫
                                  (L.etaleIso (i + 1)).inv) := by
                              simp only [Category.assoc]
                        _ = ((γ i).hom ≫
                              (biprod.snd ≫ (L.etaleIso i).hom)) ≫
                                (L.etale.d i (i + 1) ≫
                                  (L.etaleIso (i + 1)).inv) := by
                              rw [hε_snd i]
                        _ = (γ i).hom ≫ biprod.snd ≫
                              ((L.etaleIso i).hom ≫ L.etale.d i (i + 1) ≫
                                (L.etaleIso (i + 1)).inv) := by
                              simp only [Category.assoc]
                        _ = (γ i).hom ≫ biprod.snd ≫
                              stackFiniteLocallyFree_toEtaleMap Ld := by
                              rw [hLdEq]
                        _ = stackFiniteLocallyFree_toEtaleMap (pB i) ≫
                              stackFiniteLocallyFree_toEtaleMap Ld := by
                              rw [grrCompProjection (γ i).hom biprod.snd
                                (stackFiniteLocallyFree_toEtaleMap (pB i))
                                (hγ_snd i) (stackFiniteLocallyFree_toEtaleMap Ld)]
              _ = stackFiniteLocallyFree_toEtaleMap (pA i ≫ φc) +
                    stackFiniteLocallyFree_toEtaleMap (pB i ≫ Ld) := by
                    rw [← stackFiniteLocallyFree_toEtaleMap_comp,
                      ← stackFiniteLocallyFree_toEtaleMap_comp]
          have hR : (stackFiniteLocallyFree_toEtaleMap conj ≫
                (γ (i + 1)).hom) ≫ biprod.snd =
              stackFiniteLocallyFree_toEtaleMap (pA i ≫ φc) +
                stackFiniteLocallyFree_toEtaleMap (pB i ≫ Ld) := by
            calc
              (stackFiniteLocallyFree_toEtaleMap conj ≫ (γ (i + 1)).hom) ≫
                  biprod.snd
                  = stackFiniteLocallyFree_toEtaleMap conj ≫
                      ((γ (i + 1)).hom ≫ biprod.snd) := by
                    simp only [Category.assoc]
              _ = stackFiniteLocallyFree_toEtaleMap conj ≫
                    stackFiniteLocallyFree_toEtaleMap (pB (i + 1)) := by
                    rw [hγ_snd (i + 1)]
              _ = stackFiniteLocallyFree_toEtaleMap (conj ≫ pB (i + 1)) := by
                    rw [stackFiniteLocallyFree_toEtaleMap_comp]
              _ = stackFiniteLocallyFree_toEtaleMap (pA i ≫ φc + pB i ≫ Ld) := by
                    rw [hconj_pB]
              _ = stackFiniteLocallyFree_toEtaleMap (pA i ≫ φc) +
                    stackFiniteLocallyFree_toEtaleMap (pB i ≫ Ld) := by
                    rw [stackFiniteLocallyFree_toEtaleMap_add]
          rw [hL, hR]
      have htarget : (γ i).hom ≫ (ε i).hom ≫ Msmall ≫ (ε (i + 1)).inv ≫
          (γ (i + 1)).inv = stackFiniteLocallyFree_toEtaleMap conj := by
        calc
          (γ i).hom ≫ (ε i).hom ≫ Msmall ≫ (ε (i + 1)).inv ≫
              (γ (i + 1)).inv
              = ((γ i).hom ≫ (ε i).hom ≫ Msmall ≫ (ε (i + 1)).inv) ≫
                  (γ (i + 1)).inv := by
                simp only [Category.assoc]
          _ = (stackFiniteLocallyFree_toEtaleMap conj ≫ (γ (i + 1)).hom) ≫
                (γ (i + 1)).inv := by
                rw [hcancel]
          _ = stackFiniteLocallyFree_toEtaleMap conj := by
                rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hleft : (eIso i).hom ≫ Csmall.d i (i + 1) ≫ (eIso (i + 1)).inv =
          stackFiniteLocallyFree_toEtaleMap conj := by
        calc
          (eIso i).hom ≫ Csmall.d i (i + 1) ≫ (eIso (i + 1)).inv
              = (γ i).hom ≫ (ε i).hom ≫
                  ((XIsoSmall i).inv ≫ Csmall.d i (i + 1) ≫
                    (XIsoSmall (i + 1)).hom) ≫
                  (ε (i + 1)).inv ≫ (γ (i + 1)).inv := by
                dsimp only [eIso]
                simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
                  Category.assoc]
          _ = (γ i).hom ≫ (ε i).hom ≫ Msmall ≫
                  (ε (i + 1)).inv ≫ (γ (i + 1)).inv := rfl
          _ = stackFiniteLocallyFree_toEtaleMap conj := htarget
      have hfield : (eIso i).hom ≫ Csmall.d i (i + 1) =
          stackFiniteLocallyFree_toEtaleMap conj ≫ (eIso (i + 1)).hom := by
        calc
          (eIso i).hom ≫ Csmall.d i (i + 1)
              = ((eIso i).hom ≫ Csmall.d i (i + 1) ≫
                  (eIso (i + 1)).inv) ≫ (eIso (i + 1)).hom := by
                simp only [Category.assoc]
                rw [Iso.inv_hom_id, Category.comp_id]
          _ = stackFiniteLocallyFree_toEtaleMap conj ≫ (eIso (i + 1)).hom := by
                rw [hleft]
      simpa only [conj] using hfield
    · have hrelfalse : ¬ (ComplexShape.up ℤ).Rel i j := by
        rw [ComplexShape.up_Rel]
        exact fun h => hij h.symm
      have hdS : Csmall.d i j = 0 := Csmall.shape i j hrelfalse
      have hdB : Cbig.d i j = 0 := Cbig.shape i j hrelfalse
      rw [hdS, hdB]
      simp only [comp_zero, zero_comp,
        stackFiniteLocallyFree_toEtaleMap_zero]

@[simp] theorem mappingCone_lower {K L : StackBoundedLocallyFreeComplex X}
    (f : StackBoundedLocallyFreeComplexMap K L) :
    (mappingCone f).lower = min (K.lower - 1) L.lower := by rfl

@[simp] theorem mappingCone_upper {K L : StackBoundedLocallyFreeComplex X}
    (f : StackBoundedLocallyFreeComplexMap K L) :
    (mappingCone f).upper = max K.upper L.upper := by rfl

@[simp] theorem mappingCone_term {K L : StackBoundedLocallyFreeComplex X}
    (f : StackBoundedLocallyFreeComplexMap K L) (i : ℤ) :
    (mappingCone f).term i =
      stackFiniteLocallyFree_biprod (K.term (i + 1)) (L.term i) := by rfl

@[simp] theorem mappingCone_etale {K L : StackBoundedLocallyFreeComplex X}
    (f : StackBoundedLocallyFreeComplexMap K L) :
    (mappingCone f).etale =
      CochainComplex.mappingCone (StackBoundedLocallyFreeComplexMap.etaleMap f) := by
  rfl

end StackBoundedLocallyFreeComplex

end HodgeAtoms.Stack

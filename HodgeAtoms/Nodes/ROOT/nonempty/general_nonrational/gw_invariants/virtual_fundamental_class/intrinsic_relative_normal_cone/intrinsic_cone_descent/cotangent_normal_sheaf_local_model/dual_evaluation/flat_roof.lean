module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Sites.LeftExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

/-- Given chain maps `p : P₀ ⟶ X` and `q : P₁ ⟶ X` with `q` inverted by the derived
localization, there is a K-flat flat-term complex `P₂` mapping to `P₀` by a
quasi-isomorphism and to `P₁` so that the two composites to `X` are homotopic. -/
theorem exists_flat_roof
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {P₀ P₁ X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
    (p : P₀ ⟶ X) (q : P₁ ⟶ X)
    (hq : IsIso ((DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))).map q)) :
    ∃ (P₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
      (a : P₂ ⟶ P₀) (b : P₂ ⟶ P₁),
      (CochainComplex.IsKFlat P₂ ∧ ∀ i, Flat R (P₂.X i)) ∧
        IsIso ((DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))).map a) ∧
          Nonempty (Homotopy (a ≫ p) (b ≫ q)) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let π := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have hq' : QuasiIso q := (DerivedCategory.isIso_Q_map_iff_quasiIso A q).mp hq
  have hqW : (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (π.map q) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff q).mpr hq'
  let φ : (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).LeftFraction (π.obj P₀) (π.obj P₁) :=
    { Y' := π.obj X, f := π.map p, s := π.map q, hs := hqW }
  obtain ⟨ψ, hψ⟩ := φ.exists_rightFraction
  obtain ⟨Z, hZ⟩ := HomotopyCategory.quotient_obj_surjective ψ.X'
  let s' : π.obj Z ⟶ π.obj P₀ := eqToHom hZ ≫ ψ.s
  let f' : π.obj Z ⟶ π.obj P₁ := eqToHom hZ ≫ ψ.f
  have hs' : s' ≫ π.map p = f' ≫ π.map q := by
    dsimp [s', f']
    calc
      (eqToHom hZ ≫ ψ.s) ≫ π.map p
          = eqToHom hZ ≫ (ψ.s ≫ π.map p) := Category.assoc _ _ _
      _ = eqToHom hZ ≫ (ψ.f ≫ π.map q) := by rw [hψ]
      _ = (eqToHom hZ ≫ ψ.f) ≫ π.map q := (Category.assoc _ _ _).symm
  obtain ⟨a, ha⟩ := π.map_surjective s'
  obtain ⟨b, hb⟩ := π.map_surjective f'
  have hπ : π.map (a ≫ p) = π.map (b ≫ q) := by
    rw [π.map_comp, π.map_comp, ha, hb]
    exact hs'
  have hhom : Homotopy (a ≫ p) (b ≫ q) :=
    HomotopyCategory.homotopyOfEq (a ≫ p) (b ≫ q) hπ
  have hZiso : (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (eqToHom hZ) := by
    intro i
    infer_instance
  have haW : (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (π.map a) := by
    rw [ha]
    dsimp [s']
    exact (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).comp_mem _ _ hZiso ψ.hs
  have haQ : QuasiIso a := (HomotopyCategory.quotient_map_mem_quasiIso_iff a).mp haW
  have haIso : IsIso ((DerivedCategory.Q (C := A)).map a) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A a).mpr haQ
  obtain ⟨P₂, π₂, hπ₂, hflatPres, hkflat⟩ :=
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules (R := R) Z
  have hflat : ∀ i, Flat R (P₂.X i) := by
    intro i
    rw [Flat, exactFunctor_iff]
    exact ⟨hflatPres i, inferInstance⟩
  have hπ₂Iso : IsIso ((DerivedCategory.Q (C := A)).map π₂) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A π₂).mpr hπ₂
  refine ⟨P₂, π₂ ≫ a, π₂ ≫ b, ⟨hkflat, hflat⟩, ?_, ?_⟩
  · haveI := hπ₂Iso
    haveI := haIso
    rw [Functor.map_comp]
    infer_instance
  · refine ⟨?_⟩
    simpa only [Category.assoc] using hhom.compLeft π₂

end HodgeAtoms.Stack

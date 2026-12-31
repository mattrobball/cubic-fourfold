module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_profile

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_split.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_weight
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form


public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Sheaf

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

universe u


local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
local notation "Base" S:arg => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) a b

local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)


open CategoryTheory.Limits

/-- A map killed by the operator of a spectral retract factors through the summand. -/
theorem bigJFixed_spectral_absorb {C : Type*} [Category* C] [Preadditive C] {T X Z : C}
    {e : T ⟶ T} {P : Retract X T} (h : bigJFixed_spectral_retract e P) (m : T ⟶ Z) (hm : e ≫ m = 0) :
    P.r ≫ P.i ≫ m = m := by
  obtain ⟨h₁,h₂,h₃⟩ := (bigJFixed_spectral_retract_iff ..).mp h
  have a : (e + P.r ≫ P.i) ≫ e = e ≫ e := by
    rw [Preadditive.add_comp,Category.assoc,h₁,comp_zero,add_zero]
  have b : (e + P.r ≫ P.i) ≫ P.r ≫ P.i = P.r ≫ P.i := by
    rw [Preadditive.add_comp,← Category.assoc e,h₂,zero_comp,zero_add,Category.assoc,P.retract_assoc]
  refine (cancel_epi (e + P.r ≫ P.i)).mp ?_
  rw [← Category.assoc P.r,← Category.assoc,b,Preadditive.add_comp,hm,zero_add]

/-- **The fixed triangle.** At one scalar the summand of the absolute theory, the dual of the
summand of the sections and the summand of the domain term form a distinguished triangle, whose
second map is the obstruction arrow followed by the domain map; the restriction of the absolute
comparison map to the summand is compatible with the reference triangle on both sides. The summands
of the sections and of the domain term are given in advance. -/
theorem bigJFixed_fixed_triangle {Q : StackInGroupoids.{0}} {U K T S G B Xc V : D[Q]}
    {u : U ⟶ U} {d : V ⟶ V} {t : K ⟶ K} {y : T ⟶ T} {a : U ⟶ V} {c : S ⟶ U⟦(1 : ℤ)⟧}
    {j : S ≅ T} {Θ : V ≅ complexDual B} {ψ : complexDual B ⟶ G} {tr : G ⟶ T}
    (split : bigJFixed_series_split u d t y a c j Θ ψ tr)
    (s : B ⟶ B) (hs : d ≫ Θ.hom = Θ.hom ≫ complexDualMap s)
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))))
    (hone : ∀ X : D[Q], derivedUnitAction (Z := Q) σ X = 𝟙 X)
    {A Y₀ K₀ X : D[Q]} (J : Retract A U) (Pf : Retract Y₀ B) (Pk : Retract K₀ K) (Pt : Retract X T)
    (hJ : bigJFixed_spectral_retract (u - derivedUnitAction (Z := Q) σ U) J)
    (hPf : bigJFixed_spectral_retract (s - derivedUnitAction (Z := Q) σ B) Pf)
    (hPk : bigJFixed_spectral_retract (t - derivedUnitAction (Z := Q) σ K) Pk)
    (hPt : bigJFixed_spectral_retract
      ((fun v : T ⟶ T => v ≫ v)^[2] (y - derivedUnitAction (Z := Q) σ T)) Pt)
    (φ : U ⟶ Xc) (p : Xc ⟶ G) (m : T ⟶ Xc⟦(1 : ℤ)⟧)
    (h₁ : a ≫ Θ.hom ≫ ψ = φ ≫ p) (h₂ : c ≫ φ⟦(1 : ℤ)⟧' = j.hom ≫ m) (hy : y ≫ m = m) :
    ∃ (α : A ⟶ complexDual Y₀) (δ : X ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk α (complexDualMap Pf.r ≫ (ψ ≫ tr) ≫ Pt.r) δ ∈ distTriang D[Q] ∧
      α ≫ complexDualMap Pf.r ≫ ψ = (J.i ≫ φ) ≫ p ∧
      δ ≫ (J.i ≫ φ)⟦(1 : ℤ)⟧' = Pt.i ≫ m := by
  obtain ⟨R,hRi,hRr,hR⟩ := bigJFixed_spectral_dual s (derivedUnitAction (Z := Q) σ B) Pf hPf
  rw [hone,complexDualMap_id] at hR
  obtain ⟨r₁,r₂,r₃⟩ := (bigJFixed_spectral_retract_iff ..).mp hR
  let L : Retract (complexDual Y₀) V := ⟨R.i ≫ Θ.inv,Θ.hom ≫ R.r,by simp⟩
  have hd : d = Θ.hom ≫ complexDualMap s ≫ Θ.inv := by
    rw [← Category.assoc,← hs,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hL : bigJFixed_spectral_retract (d - derivedUnitAction (Z := Q) σ V) L := by
    have e : d - derivedUnitAction (Z := Q) σ V = Θ.hom ≫ (complexDualMap s - 𝟙 _) ≫ Θ.inv := by
      rw [hone,hd]; simp
    refine (bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,?_⟩
    · rw [e]
      change (R.i ≫ Θ.inv) ≫ Θ.hom ≫ (complexDualMap s - 𝟙 _) ≫ Θ.inv = 0
      rw [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,r₁,zero_comp]
    · rw [e]
      change (Θ.hom ≫ (complexDualMap s - 𝟙 _) ≫ Θ.inv) ≫ Θ.hom ≫ R.r = 0
      rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,r₂,comp_zero]
    · have f : d - derivedUnitAction (Z := Q) σ V + L.r ≫ L.i =
          Θ.hom ≫ ((complexDualMap s - 𝟙 _) + R.r ≫ R.i) ≫ Θ.inv := by
        rw [e]
        change _ + (Θ.hom ≫ R.r) ≫ R.i ≫ Θ.inv = _
        simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc]
      rw [f]
      infer_instance
  obtain ⟨X₄,P₄,sm⟩ := (bigJFixed_series_split_iff ..).mp split σ J L Pk hJ hL hPk
  obtain ⟨-,h₄,-,δ,htri,hcomp⟩ := (bigJFixed_series_summand_iff ..).mp sm
  have h₄' : bigJFixed_spectral_retract
      ((fun v : T ⟶ T => v ≫ v)^[2] (y - derivedUnitAction (Z := Q) σ T)) P₄ := h₄
  obtain ⟨i,hi⟩ := bigJFixed_spectral_iso h₄' hPt (Iso.refl T) (by simp)
  rw [Iso.refl_hom,Category.comp_id] at hi
  have hz : ((fun v : T ⟶ T => v ≫ v)^[2] (y - derivedUnitAction (Z := Q) σ T)) ≫ m = 0 := by
    have z : (y - derivedUnitAction (Z := Q) σ T) ≫ m = 0 := by
      rw [hone,Preadditive.sub_comp,hy,Category.id_comp,sub_self]
    change ((_ ≫ _) ≫ _ ≫ _) ≫ m = 0
    simp only [Category.assoc]
    rw [z]
    simp only [comp_zero]
  obtain ⟨f₁,f₂⟩ := hcomp φ p m h₁ h₂ (bigJFixed_spectral_absorb h₄' m hz)
  have hir : P₄.r ≫ i.hom = Pt.r := by
    have q := bigJFixed_spectral_retract_unique h₄' hPt
    have := congrArg (fun f => f ≫ Pt.r) q
    simp only [Category.assoc,Pt.retract,Category.comp_id] at this
    rw [← hi] at this
    simpa using this
  have hLi : L.i ≫ Θ.hom = complexDualMap Pf.r := by
    change (R.i ≫ Θ.inv) ≫ Θ.hom = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,hRi]
  refine ⟨J.i ≫ a ≫ L.r,i.inv ≫ δ,?_,?_,?_⟩
  · refine isomorphic_distinguished _ htri _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) i.symm (by simp) ?_ (by simp))
    change (complexDualMap Pf.r ≫ (ψ ≫ tr) ≫ Pt.r) ≫ i.inv = 𝟙 _ ≫ L.i ≫ Θ.hom ≫ (ψ ≫ tr) ≫ P₄.r
    rw [Category.id_comp,← hir,← Category.assoc L.i,hLi]
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · rw [← f₁,← hLi]
    simp only [Category.assoc]
  · rw [Category.assoc,f₂,← hi,Category.assoc,Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack

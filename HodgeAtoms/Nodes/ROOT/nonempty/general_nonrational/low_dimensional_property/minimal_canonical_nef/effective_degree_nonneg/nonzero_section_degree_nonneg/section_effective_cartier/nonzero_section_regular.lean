module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic

/-!
A nonzero global section of an invertible sheaf on an integral proper curve is a regular
section: the induced morphism of `𝒪_X`-modules `𝒪_X → L` is a monomorphism.

Invertibility is Tau Ceti's `SheafOfModules.isInvertible`. On a trivializing chart the
morphism is multiplication by the coordinate of the section. Integrality makes that
coordinate a nonzero element of a domain, so multiplication by it is injective, and the
germ at the generic point detects the section.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- On an integral proper curve, a nonzero global section of an invertible `𝒪_X`-module
induces a monomorphism `𝒪_X → L`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.nonzero_section_regular"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.nonzero_section_regular»
    (X : Scheme.{0}) (f : X ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsProper f]
    (_hcurve : Order.krullDim (X : Type) = (1 : WithBot ℕ∞))
    (L : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (s : L.sections) (hs : s.val (op ⊤) ≠ 0) :
    Mono (L.unitHomEquiv.symm s) := by
  classical
  let φ : SheafOfModules.unit X.ringCatSheaf ⟶ L := L.unitHomEquiv.symm s
  -- Restriction of sections of an invertible sheaf on an integral scheme, to a nonempty open,
  -- is injective. On each trivializing chart the coordinate reduces this to the structure sheaf.
  have hresinj {U V : X.Opens} (i : V ⟶ U) (hV : Nonempty V) :
      Function.Injective (L.presheaf.map i.op) := by
    intro a b hab
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L
    let fam : t.I → X.Opens := fun j ↦ U ⊓ t.X j
    let FL : TopCat.Sheaf AddCommGrpCat X := ⟨L.presheaf, Scheme.Modules.isSheaf L⟩
    apply FL.eq_of_locally_eq' fam U (fun _ ↦ homOfLE inf_le_left)
    · intro x hx
      have hsup : ⨆ j, t.X j = ⊤ := by
        simpa [IsOpenCover] using (Opens.coversTop_iff (X : Type) t.X).mp t.coversTop
      have hxsup : x ∈ ⨆ j, t.X j := by
        rw [hsup]
        exact Opens.mem_top x
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxsup
      exact Opens.mem_iSup.mpr ⟨j, hx, hj⟩
    · intro j
      by_cases hW : Nonempty (fam j)
      · let Wj : X.Opens := fam j
        let Z : X.Opens := V ⊓ Wj
        have hZ : Nonempty Z :=
          ⟨⟨genericPoint X,
            @TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem X inferInstance V hV,
            @TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem X inferInstance Wj hW⟩⟩
        let k : Z ⟶ Wj := homOfLE inf_le_right
        let inclW : Wj ⟶ U := homOfLE inf_le_left
        let inclZ : Z ⟶ V := homOfLE inf_le_left
        let aW : Γ(L, Wj) := L.presheaf.map inclW.op a
        let bW : Γ(L, Wj) := L.presheaf.map inclW.op b
        have habZ : L.presheaf.map k.op aW = L.presheaf.map k.op bW := by
          have hop : k ≫ inclW = inclZ ≫ i := Subsingleton.elim _ _
          simp only [aW, bW, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hop]
          simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hab]
        let m : Wj ⟶ t.X j := homOfLE inf_le_right
        let coord := Scheme.Modules.trivializationCoordinate L (t.iso j) m
        have hcoord : coord aW = coord bW := by
          apply map_injective_of_isIntegral X (H := hZ) k
          rw [← Scheme.Modules.trivializationCoordinate_map L (t.iso j) m k aW,
            ← Scheme.Modules.trivializationCoordinate_map L (t.iso j) m k bW, habZ]
        exact coord.injective hcoord
      · apply TopCat.Presheaf.section_ext FL
        intro x hx
        exact (hW ⟨⟨x, hx⟩⟩).elim
  have hsec {U V : X.Opens} (incl : U ⟶ V) :
      L.presheaf.map incl.op (s.val (op V)) = s.val (op U) := by
    dsimp only [Scheme.Modules.presheaf]
    exact L.val.sections_property s incl.op
  -- The carrier of the unit sheaf is the underlying ring of `ringCatSheaf`, and a section of `L`
  -- is an element of the module `L` evaluates to.
  have hunit (Uo : (Opens X)ᵒᵖ) :
      ((SheafOfModules.unit X.ringCatSheaf).val.obj Uo : Type) =
        X.ringCatSheaf.obj.obj Uo := rfl
  have hobj (Uo : (Opens X)ᵒᵖ) :
      ((L.val.presheaf ⋙ forget AddCommGrpCat).obj Uo) = (L.val.obj Uo : Type) := rfl
  -- `unitHomEquiv.symm` is multiplication by the section, with scalar in that ring.
  have hact (Uo : (Opens X)ᵒᵖ)
      (r : (SheafOfModules.unit X.ringCatSheaf).val.obj Uo) :
      (φ.val.app Uo).hom r =
        (cast (hunit Uo) r) • (cast (hobj Uo) (s.val Uo) : L.val.obj Uo) := by
    let R := X.ringCatSheaf.obj.obj Uo
    let rR : R := cast (hunit Uo) r
    let sM : L.val.obj Uo := cast (hobj Uo) (s.val Uo)
    let oneU : (SheafOfModules.unit X.ringCatSheaf).val.obj Uo :=
      cast (hunit Uo).symm (1 : R)
    have h1 : (φ.val.app Uo).hom oneU = sM := by
      have hcoe := SheafOfModules.unitHomEquiv_apply_coe L φ Uo
      rw [show SheafOfModules.unitHomEquiv L φ = s from
        (SheafOfModules.unitHomEquiv L).apply_symm_apply s] at hcoe
      simpa [oneU, sM, hobj] using hcoe.symm
    have hone : rR • oneU = r := by
      simp [rR, oneU, smul_eq_mul, mul_one]
    calc (φ.val.app Uo).hom r
        = (φ.val.app Uo).hom (rR • oneU) := by rw [hone]
      _ = rR • (φ.val.app Uo).hom oneU := (φ.val.app Uo).hom.map_smul _ _
      _ = rR • sM := by rw [h1]
  refine (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map ?_
  simp only [SheafOfModules.forget_map]
  rw [PresheafOfModules.mono_iff_surjective]
  intro Uo
  rw [injective_iff_map_eq_zero]
  intro r hr
  let W : X.Opens := Uo.unop
  let rR : X.ringCatSheaf.obj.obj Uo := cast (hunit Uo) r
  let sU : L.val.obj Uo := cast (hobj Uo) (s.val Uo)
  have hrMul : rR • sU = 0 := by
    rw [← hact Uo r]
    exact hr
  by_cases hW : Nonempty W
  · have hcarrier : (X.ringCatSheaf.obj.obj Uo : Type) = Γ(X, W) := rfl
    let rO : Γ(X, W) := cast hcarrier rR
    have hrO : rO = 0 := by
      have hη : genericPoint X ∈ W :=
        @TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem X inferInstance W hW
      apply germ_injective_of_isIntegral X (genericPoint X) hη
      rw [map_zero]
      let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L
      have hsup : ⨆ i, t.X i = ⊤ := by
        simpa [IsOpenCover] using (Opens.coversTop_iff (X : Type) t.X).mp t.coversTop
      have hηc : genericPoint X ∈ ⨆ i, t.X i := by
        rw [hsup]
        exact Opens.mem_top _
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hηc
      let Z : X.Opens := W ⊓ t.X j
      have hZ : Nonempty Z := ⟨⟨genericPoint X, hη, hj⟩⟩
      have hηZ : genericPoint X ∈ Z := ⟨hη, hj⟩
      let k : Z ⟶ W := homOfLE inf_le_left
      let m : Z ⟶ t.X j := homOfLE inf_le_right
      let sZ : Γ(L, Z) := s.val (op Z)
      let a : Γ(X, Z) := Scheme.Modules.trivializationCoordinate L (t.iso j) m sZ
      let eZ : Γ(L, Z) :=
        L.presheaf.map m.op (Scheme.Modules.trivializationGenerator L (t.iso j))
      have hsZ : sZ = a • eZ :=
        Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
          L (t.iso j) m sZ
      have ha : a ≠ 0 := by
        intro ha0
        have hsZ0 : sZ = 0 := by rw [hsZ, ha0, zero_smul]
        let incl : Z ⟶ ⊤ := homOfLE le_top
        have hrest : L.presheaf.map incl.op (s.val (op ⊤)) = sZ := hsec incl
        exact hs (hresinj incl hZ (by rw [hrest, hsZ0]; exact (map_zero _).symm))
      let rZ : Γ(X, Z) := X.presheaf.map k.op rO
      have hrZ : rZ • sZ = 0 := by
        have hsZW : L.presheaf.map k.op (s.val (op W)) = sZ := hsec k
        let sW : Γ(L, W) := s.val (op W)
        have hrW : rO • sW = (0 : Γ(L, W)) := by
          simpa [rO, sW, sU, hcarrier, hobj, W] using hrMul
        rw [← hsZW, ← Scheme.Modules.map_smul L k rO sW, hrW, map_zero]
      have hcoeff : rZ * a = 0 := by
        let coord := Scheme.Modules.trivializationCoordinate L (t.iso j) m
        have hgen : coord eZ = 1 :=
          Scheme.Modules.trivializationCoordinate_map_trivializationGenerator L (t.iso j) m
        have hcoord : coord ((rZ * a) • eZ) = rZ * a := by
          rw [coord.map_smul, hgen, smul_eq_mul, mul_one]
        rw [← hcoord, mul_smul, ← hsZ, hrZ, map_zero]
      have hdomain : IsDomain Γ(X, Z) :=
        @IsIntegral.component_integral X inferInstance Z hZ
      have hrZ0 : rZ = 0 := by
        cases @eq_zero_or_eq_zero_of_mul_eq_zero _ _ _
            (@IsDomain.to_noZeroDivisors _ _ hdomain) rZ a hcoeff with
        | inl h => exact h
        | inr h => exact (ha h).elim
      have hgz : X.presheaf.germ Z (genericPoint X) hηZ rZ = 0 := by
        rw [hrZ0, map_zero]
      rw [← X.presheaf.germ_res_apply k (genericPoint X) hηZ rO]
      exact hgz
    exact hrO
  · have hbot : W = ⊥ := by
      ext x
      constructor
      · intro hx
        exact (hW ⟨⟨x, hx⟩⟩).elim
      · intro hx
        cases hx
    have hcarrier : (X.ringCatSheaf.obj.obj Uo : Type) = Γ(X, W) := rfl
    have hsub : Subsingleton Γ(X, W) := by
      rw [hbot]
      exact inferInstance
    exact hsub.elim (cast hcarrier rR) 0

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize

/-!
# Module-isolated Stacks bridge for Serre generation (Tag 01Q3)

Keeps all `StacksFrontier` imports private to avoid cross-library name collisions
(`HomologicalComplex.Acyclic.map` with `TauCeti`, `SheafOfModules.IsCoherent` with `Oka`) and
exports Serre's eventual global generation theorem for ample invertible sheaves.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory TopologicalSpace

namespace HodgeAtoms.StacksBridge

universe u

private lemma mem_nonvanishingLocus_of_over_iso_unit
    (X : Scheme.{u}) (M : X.Modules) (s : Γ(M, ⊤)) {V : X.Opens} {y : X} (hy : y ∈ V)
    (e : M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
    (hs : e.hom.val.app (op (Over.mk (𝟙 V))) (M.presheaf.map V.leTop.op s) = (1 : Γ(X, V))) :
    y ∈ Stacks.Ample.nonvanishingLocus M s := by
  let t : Stacks.SheafDescent.Trivialization X.presheaf M.val V :=
    { θ := fun W h =>
        { toFun := fun m => e.hom.val.app (op (Over.mk h)) m
          invFun := fun r => e.inv.val.app (op (Over.mk h)) r
          map_add' := map_add _
          map_smul' := fun r a => (e.hom.val.app (op (Over.mk h))).hom.map_smul r a
          left_inv := fun m =>
            congrArg (fun φ => φ.val.app (op (Over.mk h)) m) e.hom_inv_id
          right_inv := fun r =>
            congrArg (fun φ => φ.val.app (op (Over.mk h)) r) e.inv_hom_id }
      θ_naturality := fun {W W'} h h' m => by
        have hn := congrArg (fun φ => φ m)
          (e.hom.val.naturality (Over.homMk h' (rfl) : Over.mk (h' ≫ h) ⟶ Over.mk h).op)
        exact hn }
  rw [Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit t s hy]
  have htriv : Stacks.NonvanishingOpen.trivTop t s = (1 : Γ(X, V)) := hs
  rw [htriv, map_one]
  exact isUnit_one

private lemma exists_over_iso_unit_of_mem_nonvanishingLocus
    (X : Scheme.{u}) (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤))
    {y : X} (hy : y ∈ Stacks.Ample.nonvanishingLocus M s) :
    ∃ (V : X.Opens) (_ : y ∈ V)
      (e : M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)),
      e.hom.val.app (op (Over.mk (𝟙 V))) (M.presheaf.map V.leTop.op s) = (1 : Γ(X, V)) := by
  let V := Stacks.NonvanishingOpen.nonvanishingOpen X M s
  have hyV : y ∈ V := hy
  let φ := ((Stacks.NonvanishingSpelling.toSheafOfModules X M).unitHomEquiv.symm
    ((Stacks.NonvanishingSpelling.sectionsEquiv X M).symm s)).over V
  have : IsIso φ := Stacks.NonvanishingSpelling.isIso_over_nonvanishingOpen X M s
  let e : M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V) := (asIso φ).symm
  refine ⟨V, hyV, e, ?_⟩
  have h1 : φ.val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V)) = M.presheaf.map V.leTop.op s := by
    have h0 := Stacks.NonvanishingSpelling.unitHom_app X M s V (1 : Γ(X, V))
    rw [one_smul] at h0
    exact h0
  have h2 := congrArg (e.hom.val.app (op (Over.mk (𝟙 V)))) h1.symm
  have h3 : e.hom.val.app (op (Over.mk (𝟙 V))) (φ.val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V))) =
      (1 : Γ(X, V)) :=
    congrArg (fun ψ => ψ.val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V))) (asIso φ).hom_inv_id
  exact h2.trans h3

private noncomputable def stacksTensorToTauCetiIso
    (X : Scheme.{u}) (A B : X.Modules) :
    letI := Stacks.SheafInternalHom.schemeMonoidalCategory X
    (A ⊗ B) ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf A B := by
  letI := Stacks.SheafInternalHom.schemeMonoidalCategory X
  let e1 : (A ⊗ B) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj A).obj B :=
    (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A).app B
  let e2 : ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj A).obj B ≅
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (A.val ⊗ B.val) :=
    eqToIso (by
      change (Stacks.SheafOfModules.Tensor.sheafification _).obj
        (Stacks.PresheafOfModules.tensorObj A.val B.val) = _
      rw [Stacks.SheafOfModules.Tensor.sheafification_def]
      rfl)
  exact e1 ≪≫ e2 ≪≫ (TauCeti.SheafOfModules.tensorProductIso X.sheaf A B).symm

private noncomputable def overIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (V : X.Opens) :
    M.over V ≅ N.over V where
  hom := e.hom.over V
  inv := e.inv.over V
  hom_inv_id := by
    ext U m
    exact congrArg (fun φ => φ.val.app (op U.unop.left) m) e.hom_inv_id
  inv_hom_id := by
    ext U m
    exact congrArg (fun φ => φ.val.app (op U.unop.left) m) e.inv_hom_id

/-- Module-isolated Stacks Tag 01Q3 (clauses (4) ⇒ (1) ⇒ (7)): on a quasi-compact scheme `X`
with an invertible `𝒪_X`-module `L` whose positive tensor powers `P n` have affine nonvanishing
loci forming a basis of `X`, every finite-type quasi-coherent `𝒪_X`-module `E` is eventually
generated by finitely many global sections after twisting by `P n`. -/
public theorem stacks_ample_serre_generation
    (X : Scheme.{u}) [CompactSpace X]
    (L : X.Modules)
    (hLinv : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (L.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)))
    (P : ℕ → X.Modules)
    (e0 : P 0 ≅ SheafOfModules.unit X.ringCatSheaf)
    (eS : ∀ n, P (n + 1) ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf (P n) L)
    (hbasis : ∀ (W : X.Opens) (x : X), x ∈ W →
      ∃ (n : ℕ) (s : Γ(P n, ⊤)) (U : X.Opens),
        1 ≤ n ∧ IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
        ∀ y : X, y ∈ U ↔
          ∃ (V : X.Opens) (_ : y ∈ V)
            (e : (P n).over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)),
            e.hom.val.app (op (Over.mk (𝟙 V)))
              ((P n).presheaf.map V.leTop.op s) = (1 : Γ(X, V)))
    (E : X.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ σ : (TauCeti.SheafOfModules.tensorProduct X.sheaf E (P n)).GeneratingSections,
        Finite σ.I := by
  have : Stacks.Ample.IsInvertibleModule X L :=
    Stacks.InvertibleRankOneScheme.isInvertibleModule_of_forall_exists_mem_isoUnit_over X L hLinv
  -- Build isomorphisms `ePow n : P n ≅ tensorPowModule X L n`
  have hePow : ∀ n : ℕ, Nonempty (P n ≅ Stacks.Ample.tensorPowModule X L (n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨e0 ≪≫ (Stacks.Ample.tensorPowModuleZeroIso X L).symm⟩
    | succ k ih =>
      obtain ⟨ek⟩ := ih
      let _ := Stacks.SheafInternalHom.schemeMonoidalCategory X
      let e1 : P (k + 1) ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf (P k) L := eS k
      let e2 : TauCeti.SheafOfModules.tensorProduct X.sheaf (P k) L ≅
          TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L (k : ℤ))
            (Stacks.Ample.tensorPowModule X L 1) :=
        TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf ek ≪≫
          TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
            (Stacks.Ample.tensorPowModuleOneIso X L).symm
      let e3 : TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L (k : ℤ))
            (Stacks.Ample.tensorPowModule X L 1) ≅
          Stacks.Ample.tensorPowModule X L ((k : ℤ) + 1) :=
        (stacksTensorToTauCetiIso X _ _).symm ≪≫
          (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
            (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _).app _ ≪≫
          Stacks.Ample.tensorPowModuleAddIso X L (k : ℤ) 1
      refine ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ eqToIso ?_⟩
      congr 1
  -- Prove `Stacks.Ample.IsAmple X L` from `hbasis`
  have hAmple : Stacks.Ample.IsAmple X L := by
    refine ⟨inferInstance, fun x => ?_⟩
    obtain ⟨n, s, U, hn, hUaff, hxU, _, hUiff⟩ := hbasis ⊤ x (Opens.mem_top x)
    obtain ⟨ep⟩ := hePow n
    refine ⟨n, hn, ep.hom.app ⊤ s, U, ?_, hxU, hUaff⟩
    ext y
    rw [SetLike.mem_coe, hUiff y, Stacks.Ample.nonvanishingLocus_congr ep s]
    have : Stacks.Ample.IsInvertibleModule X (P n) :=
      Stacks.InvertibleRankOneScheme.isInvertibleModule_of_forall_exists_mem_isoUnit_over X (P n)
        (fun z => by
          obtain ⟨V, hzV, ⟨eV⟩⟩ := Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over X
            (Stacks.Ample.tensorPowModule X L (n : ℤ)) z
          exact ⟨V, hzV, ⟨overIso ep V ≪≫ eV⟩⟩)
    constructor
    · rintro ⟨V, hyV, e, hs⟩
      exact mem_nonvanishingLocus_of_over_iso_unit X (P n) s hyV e hs
    · intro hy
      exact exists_over_iso_unit_of_mem_nonvanishingLocus X (P n) s hy
  -- Apply Stacks Tag 01Q3 clause (7)
  have hGen := (Stacks.AmpleLocalGeneration.quasiSeparatedSpace_and_isEventuallyGloballyGenerated_of_isAmple
    L hAmple).2 E inferInstance inferInstance
  obtain ⟨m₀, hm₀⟩ := hGen
  refine ⟨m₀.toNat, fun n hn => ?_⟩
  have hmn : m₀ ≤ (n : ℤ) := by omega
  obtain ⟨σ, hfin⟩ := hm₀ (n : ℤ) hmn
  obtain ⟨ep⟩ := hePow n
  let _ := Stacks.SheafInternalHom.schemeMonoidalCategory X
  let isoFinal : (E ⊗ Stacks.Ample.tensorPowModule X L (n : ℤ)) ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf E (P n) :=
    stacksTensorToTauCetiIso X E (Stacks.Ample.tensorPowModule X L (n : ℤ)) ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf ep.symm
  refine ⟨σ.equivOfIso isoFinal, hfin⟩

end HodgeAtoms.StacksBridge

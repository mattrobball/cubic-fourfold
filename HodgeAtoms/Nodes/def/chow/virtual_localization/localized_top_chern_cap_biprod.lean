module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_operation_rank_bound
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

theorem stackFiniteLocallyFree_biprod_rank {Z : StackInGroupoids.{u}}
    (A B : StackFiniteLocallyFreeModule Z) (a b : ℕ)
    (rankA : ∀ x, ∀ t : x.base, (A.pullback x).rank t = a)
    (rankB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = b)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackFiniteLocallyFree_biprod A B).pullback x).rank t = a + b := by
  change (A.pullback x ⊞ B.pullback x).rank t = a + b
  rw [FiniteLocallyFreeSheaf.rank_biprod_apply, rankA x t, rankB x t]

instance hasBinaryBiproducts_bigSiteModules (Z : StackInGroupoids.{u}) :
    HasBinaryBiproducts (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))) :=
  HasBinaryBiproducts.of_hasBinaryProducts

def biprodCarrierIso{Z : StackInGroupoids.{u}}
    (A B : StackFiniteLocallyFreeModule Z) :
    (stackFiniteLocallyFree_biprod A B).carrier ≅ A.carrier ⊞ B.carrier := by
  have hsplit := stackFiniteLocallyFree_biprod_splitting (M := A) (N := B)
  let i := Classical.choose hsplit
  let s := Classical.choose (Classical.choose_spec hsplit)
  have hi1 : i ≫ stackFiniteLocallyFree_biprod_snd A B = 𝟙 B.carrier :=
    (Classical.choose_spec (Classical.choose_spec hsplit)).1
  have hs1 : s ≫ stackFiniteLocallyFree_biprod_fst A B = 𝟙 A.carrier :=
    (Classical.choose_spec (Classical.choose_spec hsplit)).2.1
  have hi0 : i ≫ stackFiniteLocallyFree_biprod_fst A B = 0 :=
    (Classical.choose_spec (Classical.choose_spec hsplit)).2.2.1
  have hsum : stackFiniteLocallyFree_biprod_snd A B ≫ i +
      stackFiniteLocallyFree_biprod_fst A B ≫ s =
      𝟙 (stackFiniteLocallyFree_biprod A B).carrier :=
    (Classical.choose_spec (Classical.choose_spec hsplit)).2.2.2
  have hsnd0 : s ≫ stackFiniteLocallyFree_biprod_snd A B = 0 := by
    have e1 : s ≫ stackFiniteLocallyFree_biprod_snd A B ≫ i ≫
        stackFiniteLocallyFree_biprod_snd A B =
        s ≫ stackFiniteLocallyFree_biprod_snd A B := by
      rw [hi1, Category.comp_id]
    have e2 : s ≫ stackFiniteLocallyFree_biprod_fst A B ≫ s ≫
        stackFiniteLocallyFree_biprod_snd A B =
        s ≫ stackFiniteLocallyFree_biprod_snd A B := by
      rw [← Category.assoc s (stackFiniteLocallyFree_biprod_fst A B)
        (s ≫ stackFiniteLocallyFree_biprod_snd A B), hs1, Category.id_comp]
    have ht : s ≫ stackFiniteLocallyFree_biprod_snd A B =
        s ≫ stackFiniteLocallyFree_biprod_snd A B +
          s ≫ stackFiniteLocallyFree_biprod_snd A B := by
      have h3 : s ≫ stackFiniteLocallyFree_biprod_snd A B =
          s ≫ (stackFiniteLocallyFree_biprod_snd A B ≫ i +
            stackFiniteLocallyFree_biprod_fst A B ≫ s) ≫
            stackFiniteLocallyFree_biprod_snd A B := by
        rw [hsum]; simp
      calc s ≫ stackFiniteLocallyFree_biprod_snd A B =
            s ≫ (stackFiniteLocallyFree_biprod_snd A B ≫ i +
              stackFiniteLocallyFree_biprod_fst A B ≫ s) ≫
              stackFiniteLocallyFree_biprod_snd A B := h3
        _ = (s ≫ stackFiniteLocallyFree_biprod_snd A B ≫ i ≫
              stackFiniteLocallyFree_biprod_snd A B) +
            (s ≫ stackFiniteLocallyFree_biprod_fst A B ≫ s ≫
              stackFiniteLocallyFree_biprod_snd A B) := by
            simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        _ = s ≫ stackFiniteLocallyFree_biprod_snd A B +
            s ≫ stackFiniteLocallyFree_biprod_snd A B := by rw [e1, e2]
    have hcan : s ≫ stackFiniteLocallyFree_biprod_snd A B +
        s ≫ stackFiniteLocallyFree_biprod_snd A B =
        s ≫ stackFiniteLocallyFree_biprod_snd A B + 0 := by
      rw [add_zero]; exact ht.symm
    exact add_left_cancel_iff.mp hcan
  let f := biprod.lift (stackFiniteLocallyFree_biprod_fst A B)
    (stackFiniteLocallyFree_biprod_snd A B)
  let g := biprod.desc s i
  have h_desc_fst : g ≫ stackFiniteLocallyFree_biprod_fst A B = biprod.fst := by
    apply biprod.hom_ext' <;>
      simp [g, Category.assoc, biprod.inl_desc, biprod.inr_desc, hs1, hi0]
  have h_desc_snd : g ≫ stackFiniteLocallyFree_biprod_snd A B = biprod.snd := by
    apply biprod.hom_ext' <;>
      simp [g, Category.assoc, biprod.inl_desc, biprod.inr_desc, hsnd0, hi1]
  have h_sf : s ≫ f = biprod.inl := by
    apply biprod.hom_ext <;> simp [f, Category.assoc, hs1, hsnd0]
  have h_if : i ≫ f = biprod.inr := by
    apply biprod.hom_ext <;> simp [f, Category.assoc, hi0, hi1]
  have hgf : g ≫ f = 𝟙 (A.carrier ⊞ B.carrier) := by
    apply biprod.hom_ext <;>
      simp [f, Category.assoc, h_desc_fst, h_desc_snd]
  have hfg : f ≫ g = 𝟙 (stackFiniteLocallyFree_biprod A B).carrier := by
    show biprod.lift (stackFiniteLocallyFree_biprod_fst A B)
        (stackFiniteLocallyFree_biprod_snd A B) ≫ biprod.desc s i = _
    rw [biprod.lift_desc, add_comm]
    exact hsum
  exact ⟨f, g, hfg, hgf⟩

theorem toEtale_biprod_shortExact {Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y Z) (A B : StackFiniteLocallyFreeModule Z) :
    let E' := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_biprod A B)
    let A' := stackFiniteLocallyFree_pullback p A
    let B' := stackFiniteLocallyFree_pullback p B
    ∃ (f : stackFiniteLocallyFree_toEtale A' ⟶ stackFiniteLocallyFree_toEtale E')
      (g : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale B')
      (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact := by
  intro E' A' B'
  let e := biprodCarrierIso A B
  let inl : A.carrier ⟶ (stackFiniteLocallyFree_biprod A B).carrier := biprod.inl ≫ e.inv
  let inr : B.carrier ⟶ (stackFiniteLocallyFree_biprod A B).carrier := biprod.inr ≫ e.inv
  let fst : (stackFiniteLocallyFree_biprod A B).carrier ⟶ A.carrier := e.hom ≫ biprod.fst
  let snd : (stackFiniteLocallyFree_biprod A B).carrier ⟶ B.carrier := e.hom ≫ biprod.snd
  let f := stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p inl)
  let g := stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p snd)
  let r := stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p fst)
  let s := stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p inr)
  have hpbcomp : ∀ {M N P : StackFiniteLocallyFreeModule Z}
      (φ : M.carrier ⟶ N.carrier) (ψ : N.carrier ⟶ P.carrier),
      stackFiniteLocallyFree_pullbackMap p (φ ≫ ψ) =
        stackFiniteLocallyFree_pullbackMap p φ ≫ stackFiniteLocallyFree_pullbackMap p ψ := by
    intro M N P φ ψ
    apply SheafOfModules.hom_ext
    simp only [stackFiniteLocallyFree_pullbackMap_val, SheafOfModules.comp_val]
    simp only [Functor.map_comp]
    rfl
  have hpbid : ∀ {M : StackFiniteLocallyFreeModule Z},
      stackFiniteLocallyFree_pullbackMap p (𝟙 M.carrier) =
        𝟙 (stackFiniteLocallyFree_pullback p M).carrier := by
    intro M
    apply SheafOfModules.hom_ext
    simp only [stackFiniteLocallyFree_pullbackMap_val, SheafOfModules.id_val,
      stackFiniteLocallyFree_pullback_carrier_val, Functor.map_id]
    rfl
  have hpbzero : ∀ {M N : StackFiniteLocallyFreeModule Z},
      stackFiniteLocallyFree_pullbackMap p (0 : M.carrier ⟶ N.carrier) = 0 := by
    intro M N
    have hzM : (0 : M.carrier ⟶ N.carrier).val = 0 := rfl
    have hzP : (0 : (stackFiniteLocallyFree_pullback p M).carrier ⟶
        (stackFiniteLocallyFree_pullback p N).carrier).val = 0 := rfl
    apply SheafOfModules.hom_ext
    rw [stackFiniteLocallyFree_pullbackMap_val, hzM, hzP]
    first | rfl | (ext t x; simp [TauCeti.PresheafOfModules.pushforward₀_map_app_apply])
  have hpbadd : ∀ {M N : StackFiniteLocallyFreeModule Z}
      (φ ψ : M.carrier ⟶ N.carrier),
      stackFiniteLocallyFree_pullbackMap p (φ + ψ) =
        stackFiniteLocallyFree_pullbackMap p φ + stackFiniteLocallyFree_pullbackMap p ψ := by
    intro M N φ ψ
    apply SheafOfModules.hom_ext
    simp only [stackFiniteLocallyFree_pullbackMap_val, SheafOfModules.add_val]
    first | rfl | (ext t x; simp [TauCeti.PresheafOfModules.pushforward₀_map_app_apply])
  have hcomp : ∀ {M N P : StackFiniteLocallyFreeModule Z}
      (φ : M.carrier ⟶ N.carrier) (ψ : N.carrier ⟶ P.carrier),
      stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p (φ ≫ ψ)) =
        stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p φ) ≫
          stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p ψ) := by
    intro M N P φ ψ
    rw [hpbcomp, stackFiniteLocallyFree_toEtaleMap_comp]
  have hid : ∀ {M : StackFiniteLocallyFreeModule Z},
      stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p (𝟙 M.carrier)) =
        𝟙 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p M)) := by
    intro M
    rw [hpbid, stackFiniteLocallyFree_toEtaleMap_id]
  have hzero : ∀ {M N : StackFiniteLocallyFreeModule Z},
      stackFiniteLocallyFree_toEtaleMap
        (stackFiniteLocallyFree_pullbackMap p (0 : M.carrier ⟶ N.carrier)) = 0 := by
    intro M N
    rw [hpbzero, stackFiniteLocallyFree_toEtaleMap_zero]
  have hadd : ∀ {M N : StackFiniteLocallyFreeModule Z}
      (φ ψ : M.carrier ⟶ N.carrier),
      stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p (φ + ψ)) =
        stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p φ) +
          stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p ψ) := by
    intro M N φ ψ
    rw [hpbadd, stackFiniteLocallyFree_toEtaleMap_add]
  have w : f ≫ g = 0 := by
    dsimp only [f, g]
    rw [← hcomp]
    have h0 : inl ≫ snd = 0 := by simp [inl, snd]
    rw [h0, hzero]
  have hfr : f ≫ r = 𝟙 _ := by
    dsimp only [f, r]
    rw [← hcomp]
    have h1 : inl ≫ fst = 𝟙 _ := by simp [inl, fst]
    rw [h1, hid]
  have hsg : s ≫ g = 𝟙 _ := by
    dsimp only [s, g]
    rw [← hcomp]
    have h1 : inr ≫ snd = 𝟙 _ := by simp [inr, snd]
    rw [h1, hid]
  have hsum : r ≫ f + g ≫ s = 𝟙 _ := by
    dsimp only [r, f, g, s]
    rw [← hcomp, ← hcomp, ← hadd]
    have h1 : fst ≫ inl + snd ≫ inr = 𝟙 _ := by
      have hf : fst ≫ inl = e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv := by
        simp only [fst, inl, Category.assoc]
      have hs : snd ≫ inr = e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv := by
        simp only [snd, inr, Category.assoc]
      rw [hf, hs]
      simp only [← Category.assoc, ← Preadditive.add_comp]
      simp only [Category.assoc, ← Preadditive.comp_add, biprod.total,
        Category.comp_id, Category.id_comp, e.hom_inv_id]
    rw [h1, hid]
  let sp : (ShortComplex.mk f g w).Splitting := ⟨r, s, hfr, hsg, hsum⟩
  exact ⟨f, g, w, sp.shortExact⟩

private theorem chernOperationsDMStacks_biprod_top {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    {Z : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y.X Z)
    (A B : StackFiniteLocallyFreeModule Z) (a b : ℕ)
    (rankA : ∀ x, ∀ t : x.base, (A.pullback x).rank t = a)
    (rankB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = b)
    (m : ℤ) (z : rationalChowGroup Y.X m) :
    let E' := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_biprod A B)
    let A' := stackFiniteLocallyFree_pullback p A
    let B' := stackFiniteLocallyFree_pullback p B
    let hA' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A'.pullback x).rank t = a :=
      fun x t => by
        show ((stackFiniteLocallyFree_pullback p A).pullback x).rank t = a
        rw [stackFiniteLocallyFree_pullback_pullback]
        exact rankA ((Pseudofunctor.CoGrothendieck.map p).obj x) t
    let hB' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B'.pullback x).rank t = b :=
      fun x t => by
        show ((stackFiniteLocallyFree_pullback p B).pullback x).rank t = b
        rw [stackFiniteLocallyFree_pullback_pullback]
        exact rankB ((Pseudofunctor.CoGrothendieck.map p).obj x) t
    let hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E'.pullback x).rank t = a + b :=
      fun x t => by
        show ((stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_biprod A B)).pullback x).rank t =
          a + b
        rw [stackFiniteLocallyFree_pullback_pullback]
        exact stackFiniteLocallyFree_biprod_rank A B a b rankA rankB
          ((Pseudofunctor.CoGrothendieck.map p).obj x) t
    chernOperationsDMStacks Y hY E' (a + b) hE' (a + b) m z =
      rationalChowReindex (by omega)
        (chernOperationsDMStacks Y hY A' a hA' a (m - (b : ℤ))
          (chernOperationsDMStacks Y hY B' b hB' b m z)) := by
  intro E' A' B' hA' hB' hE'
  obtain ⟨f, g, w, hseq⟩ := toEtale_biprod_shortExact p A B
  have hwhit := ((chernOperations_whitney Y hY).2 A' E' B' a (a + b) b hA' hE' hB' f g w hseq).1 (a + b)
  have hcz : ∀ (F : StackFiniteLocallyFreeModule Y.X) (s : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = s)
      (k : ℕ), s < k → chernOperationTotal Y hY F s hF k = 0 := by
    intro F s hF k hk
    apply DirectSum.linearMap_ext
    intro d
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, chernOperationTotal_lof]
    rw [chernOperationRankBound Y hY F s hF k hk d x]
    first | exact map_zero _ | rfl
  have hsum : chernOperationTotal Y hY E' (a + b) hE' (a + b) =
      chernOperationTotal Y hY A' a hA' a * chernOperationTotal Y hY B' b hB' b := by
    rw [hwhit, Finset.sum_eq_single (a, b)]
    · intro q hq hne
      rw [Finset.mem_antidiagonal] at hq
      by_cases h1 : a < q.1
      · rw [hcz A' a hA' q.1 h1, zero_mul]
      · have h2 : b < q.2 := by
          by_contra hb
          push_neg at hb
          have hqa : q.1 = a := by omega
          have hqb : q.2 = b := by omega
          exact hne (Prod.ext hqa hqb)
        rw [hcz B' b hB' q.2 h2, mul_zero]
    · intro hmem
      have hmem2 : (a, b) ∈ Finset.antidiagonal (a + b) :=
        Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem2 hmem
  have happ := congrArg (fun T => DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d)
    (m - ((a + b : ℕ) : ℤ)) (T (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m z))) hsum
  simp only [chernOperationTotal_lof, Module.End.mul_apply] at happ
  have heq : m - (b : ℤ) - (a : ℤ) = m - ((a + b : ℕ) : ℤ) := by omega
  simp only [DirectSum.component.of] at happ
  simp only [dif_pos rfl, dif_pos heq] at happ
  rw [rationalChowReindex_eq_rec]
  exact happ

private theorem inc_eval_symm_cast {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    {j1 j2 : ℤ} (hj : j1 = j2)
    (b1 : EdidinGrahamStablePair (K := k) r j1 X.toStackOver.chowDimension)
    (b2 : EdidinGrahamStablePair (K := k) r j2 X.toStackOver.chowDimension)
    (hcod : b1.codim = b2.codim) (hpair : HEq b1.pair b2.pair)
    (hclass : HEq b1.classifying b2.classifying)
    (e : rationalChowGroup
        (b2.mixed (stackActionQuotientForget _ X.stack X.action)).X
        (j2 + b2.pair.dimension - (r : ℤ)) =
      rationalChowGroup
        (b1.mixed (stackActionQuotientForget _ X.stack X.action)).X
        (j1 + b1.pair.dimension - (r : ℤ)))
    (w2 : rationalChowGroup
        (b2.mixed (stackActionQuotientForget _ X.stack X.action)).X
        (j2 + b2.pair.dimension - (r : ℤ))) :
    DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) j2
        ((equivariantChowEval X j2 hX b2).symm w2) =
      DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) j1
        ((equivariantChowEval X j1 hX b1).symm (cast e w2)) := by
  obtain ⟨c1, s1, p1, cl1, cf1⟩ := b1
  obtain ⟨c2, s2, p2, cl2, cf2⟩ := b2
  subst hj
  have hc : c1 = c2 := hcod
  subst hc
  have hp : p1 = p2 := eq_of_heq hpair
  subst hp
  have hcl : cl1 = cl2 := eq_of_heq hclass
  subst hcl
  rfl

private theorem cast_rationalChowReindex {Y : StackInGroupoids.{u}} {n1 n2 n3 : ℤ}
    (e : rationalChowGroup Y n2 = rationalChowGroup Y n3)
    (p1 : n1 = n2) (p3 : n1 = n3) (y : rationalChowGroup Y n1) :
    cast e (rationalChowReindex (X := Y) p1 y) =
      rationalChowReindex (X := Y) p3 y := by
  subst p1
  subst p3
  cases e
  rfl

/-- Whitney formula for top Chern classes (Fulton, Intersection Theory, Theorem 3.2(e) and
Example 3.2.2; for stacks Kresch, Cycle groups for Artin stacks, Theorem 2.1.12(viii)): on
character-localized equivariant Chow homology, cap with the top Chern class of a direct sum
`A ⊕ B` of linearized bundles of constant ranks `a` and `b` is the composite of the caps with
the top Chern classes of `A` and of `B`. -/
@[blueprint "localized_top_chern_cap_biprod"]
theorem localizedTopChernCap_biprod {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (A B : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (a b : ℕ)
    (rankA : ∀ x, ∀ t : x.base, (A.pullback x).rank t = a)
    (rankB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = b) :
    localizedEquivariantChernCap X (stackFiniteLocallyFree_biprod A B) (a + b) =
      localizedEquivariantChernCap X A a * localizedEquivariantChernCap X B b := by
  apply LinearMap.ext
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul coeff x =>
    rw [localizedEquivariantChernCap_eq, localizedEquivariantChernCap_eq, localizedEquivariantChernCap_eq]
    simp only [Module.End.mul_apply, localizedEquivariantChowCap_tmul]
    congr 1
    induction x using DirectSum.induction_on with
    | zero => erw [map_zero, map_zero, map_zero]
    | of i γ₀ =>
      by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
      · let Tgrp := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
        let d := X.toStackOver.chowDimension
        let c : ℕ := (max (d - i) (d - (i - ((a + b : ℕ) : ℤ))) + 1).toNat
        have hc0 : d - i < (c : ℤ) := by omega
        have hcB : d - (i - (b : ℤ)) < (c : ℤ) := by omega
        have hcAB : d - (i - ((a + b : ℕ) : ℤ)) < (c : ℤ) := by omega
        let bp : EdidinGrahamStablePair (K := k) r i d := mkStandardStablePair i d c hc0
        let bpB : EdidinGrahamStablePair (K := k) r (i - (b : ℤ)) d :=
          ⟨bp.codim, hcB, bp.pair, bp.classifying, bp.classifies⟩
        have hcA : d - (i - (b : ℤ) - (a : ℤ)) < (bpB.codim : ℤ) := by
          change d - (i - (b : ℤ) - (a : ℤ)) < (c : ℤ); omega
        let idTest : EquivariantChowTest X := EquivariantChowTest.mk X (𝟙 X.action.action)
        have hspecAB := Classical.choose_spec
          (equivariantChowChernClass_exists X (stackFiniteLocallyFree_biprod A B) (a + b))
          idTest i hX bp hcAB γ₀
        have hspecB := Classical.choose_spec
          (equivariantChowChernClass_exists X B b) idTest i hX bp hcB γ₀
        have hspecA := Classical.choose_spec
          (equivariantChowChernClass_exists X A a) idTest (i - (b : ℤ)) hX bpB hcA
        have hcap : ∀ (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
            (j : ℕ) (w : equivariantChowTotalModule X),
            equivariantOpCap X ⟨_, equivariantOperationalChowClass_mem_ring X (j : ℤ)
              (equivariantChowChernClass X E j)⟩ w =
            (equivariantChowChernClass X E j).val idTest w := fun _ _ _ => rfl
        erw [hcap, hcap, hcap]
        simp only [equivariantChowChernClass_eq_choose]
        erw [hspecAB, hspecB]
        first | erw [hspecA] | simp only [hspecA]
        dsimp only [bpB]
        first | erw [LinearEquiv.apply_symm_apply] |
          simp only [LinearEquiv.apply_symm_apply]
        have hord := (Classical.choose_spec (equivariantChernOperations_compatible (K := k))).1
        let qF := stackActionQuotientForget Tgrp X.stack X.action
        let qg := stackActionQuotientMap Tgrp X.stack X.stack X.action X.action (𝟙 X.action.action)
        let M := bp.mixed qF
        let hM := (X.comparisons i).mixedDM bp
        let p := (bp.toQuotient qF).left.vcomp qg.left
        have hrankA' : ∀ (y : M.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
            ((stackFiniteLocallyFree_pullback p A).pullback y).rank t = a := fun y t =>
          (congrArg (fun F => F.rank t) (stackFiniteLocallyFree_pullback_pullback p A y)).trans
            (rankA ((Pseudofunctor.CoGrothendieck.map p).obj y) t)
        have hrankB' : ∀ (y : M.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
            ((stackFiniteLocallyFree_pullback p B).pullback y).rank t = b := fun y t =>
          (congrArg (fun F => F.rank t) (stackFiniteLocallyFree_pullback_pullback p B y)).trans
            (rankB ((Pseudofunctor.CoGrothendieck.map p).obj y) t)
        have hrankAB' : ∀ (y : M.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
            ((stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_biprod A B)).pullback y).rank t = a + b :=
          fun y t =>
            (congrArg (fun F => F.rank t)
              (stackFiniteLocallyFree_pullback_pullback p (stackFiniteLocallyFree_biprod A B) y)).trans
              (stackFiniteLocallyFree_biprod_rank A B a b rankA rankB
                ((Pseudofunctor.CoGrothendieck.map p).obj y) t)
        have hdeg : i - (b : ℤ) - (a : ℤ) = i - ((a + b : ℕ) : ℤ) := by omega
        have htop := chernOperationsDMStacks_biprod_top M hM p A B a b rankA rankB
          (i + (bp.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval X i hX bp γ₀)
        have hAB_ord := hord M hM (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_biprod A B))
          (a + b) (i + (bp.pair.dimension : ℤ) - (r : ℤ)) (a + b) hrankAB'
        have hB_ord := hord M hM (stackFiniteLocallyFree_pullback p B) b
          (i + (bp.pair.dimension : ℤ) - (r : ℤ)) b hrankB'
        have hA_ord := hord M hM (stackFiniteLocallyFree_pullback p A) a
          (i - (b : ℤ) + (bpB.pair.dimension : ℤ) - (r : ℤ)) a hrankA'
        dsimp only [bpB] at hspecA hA_ord ⊢
        have eproof : rationalChowGroup M.X
            ((i - (b : ℤ) - (a : ℤ)) + (bp.pair.dimension : ℤ) - (r : ℤ)) =
            rationalChowGroup M.X
            (i - ((a + b : ℕ) : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ)) :=
          congrArg (rationalChowGroup M.X) (by omega)
        have hmid : rationalChowReindex (X := M.X)
            (show (i + (bp.pair.dimension : ℤ) - (r : ℤ)) - ((a + b : ℕ) : ℤ) =
              i - ((a + b : ℕ) : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ) from by omega)
            (Classical.choose (equivariantChernOperations_compatible (K := k)) M hM
              (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_biprod A B)) (a + b)
              (i + (bp.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval X i hX bp γ₀)) =
          rationalChowReindex (X := M.X)
            (show (i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ)) - (a : ℤ) =
              i - ((a + b : ℕ) : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ) from by omega)
            (Classical.choose (equivariantChernOperations_compatible (K := k)) M hM
              (stackFiniteLocallyFree_pullback p A) a
              (i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ))
              (rationalChowReindex (X := M.X)
                (show i + (bp.pair.dimension : ℤ) - (r : ℤ) - (b : ℤ) =
                  i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ) from by omega)
                (Classical.choose (equivariantChernOperations_compatible (K := k)) M hM
                  (stackFiniteLocallyFree_pullback p B) b
                  (i + (bp.pair.dimension : ℤ) - (r : ℤ))
                  (equivariantChowEval X i hX bp γ₀)))) := by
          rw [hAB_ord, hB_ord, hA_ord]
          have hnat : ∀ (k : ℤ) (h : k = i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ))
              (x : rationalChowGroup M.X k),
              chernOperationsDMStacks M hM (stackFiniteLocallyFree_pullback p A) a hrankA' a
                  (i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ)) (rationalChowReindex h x) =
                rationalChowReindex (congrArg (fun t => t - (a : ℤ)) h)
                  (chernOperationsDMStacks M hM (stackFiniteLocallyFree_pullback p A) a hrankA' a k x) := by
            intro k h x
            rw [rationalChowReindex_eq_rec, rationalChowReindex_eq_rec]
            subst h
            rfl
          rw [hnat, rationalChowReindex_trans]
          have hinner := congrArg (rationalChowReindex (X := M.X)
            (show (i + (bp.pair.dimension : ℤ) - (r : ℤ)) - ((a + b : ℕ) : ℤ) =
                i - ((a + b : ℕ) : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ) from by omega)) htop
          rw [rationalChowReindex_trans] at hinner
          exact hinner
        have hcast : cast eproof (rationalChowReindex (X := M.X)
            (show (i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ)) - (a : ℤ) =
              (i - (b : ℤ) - (a : ℤ)) + (bp.pair.dimension : ℤ) - (r : ℤ) from by omega)
            (Classical.choose (equivariantChernOperations_compatible (K := k)) M hM
              (stackFiniteLocallyFree_pullback p A) a
              (i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ))
              (rationalChowReindex (X := M.X)
                (show i + (bp.pair.dimension : ℤ) - (r : ℤ) - (b : ℤ) =
                  i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ) from by omega)
                (Classical.choose (equivariantChernOperations_compatible (K := k)) M hM
                  (stackFiniteLocallyFree_pullback p B) b
                  (i + (bp.pair.dimension : ℤ) - (r : ℤ))
                  (equivariantChowEval X i hX bp γ₀))))) =
          rationalChowReindex (X := M.X)
            (show (i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ)) - (a : ℤ) =
              i - ((a + b : ℕ) : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ) from by omega)
            (Classical.choose (equivariantChernOperations_compatible (K := k)) M hM
              (stackFiniteLocallyFree_pullback p A) a
              (i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ))
              (rationalChowReindex (X := M.X)
                (show i + (bp.pair.dimension : ℤ) - (r : ℤ) - (b : ℤ) =
                  i - (b : ℤ) + (bp.pair.dimension : ℤ) - (r : ℤ) from by omega)
                (Classical.choose (equivariantChernOperations_compatible (K := k)) M hM
                  (stackFiniteLocallyFree_pullback p B) b
                  (i + (bp.pair.dimension : ℤ) - (r : ℤ))
                  (equivariantChowEval X i hX bp γ₀)))) :=
          cast_rationalChowReindex eproof _ _ _
        erw [inc_eval_symm_cast X hX hdeg.symm
          ⟨bp.codim, hcAB, bp.pair, bp.classifying, bp.classifies⟩
          ⟨bp.codim, hcA, bp.pair, bp.classifying, bp.classifies⟩
          rfl HEq.rfl HEq.rfl eproof]
        refine congrArg (fun w => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v)
          (i - ((a + b : ℕ) : ℤ)) ((equivariantChowEval X (i - ((a + b : ℕ) : ℤ)) hX
            ⟨bp.codim, hcAB, bp.pair, bp.classifying, bp.classifies⟩).symm w)) ?_
        exact hmid.trans hcast.symm
      · have hγ : γ₀ = 0 := by
          have hbot : EquivariantChowGroup X i = ⊥ := by
            simp [EquivariantChowGroup, hX]
          exact Subtype.ext ((Submodule.eq_bot_iff _).mp hbot γ₀.val γ₀.2)
        subst hγ
        erw [show ((DirectSum.of (fun i => ↥(EquivariantChowGroup X i)) i)
            (0 : ↥(EquivariantChowGroup X i))) = 0 from DFinsupp.single_zero i,
          map_zero, map_zero, map_zero]
    | add x₁ x₂ ih₁ ih₂ =>
      erw [map_add, map_add, map_add, ih₁, ih₂]
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

end HodgeAtoms.Stack

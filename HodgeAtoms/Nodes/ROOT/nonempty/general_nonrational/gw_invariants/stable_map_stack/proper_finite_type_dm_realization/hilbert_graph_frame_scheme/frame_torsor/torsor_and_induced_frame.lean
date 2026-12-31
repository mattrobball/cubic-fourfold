module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame.unit_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame.local_trivialization
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Sites.Canonical
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.CategoryTheory.Sites.Over.Basic
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback

public section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

universe u

noncomputable section

/-- The relative line-isomorphism scheme of a genus-zero prestable family has Zariski-local
sections when the two lines are isomorphic on geometric fibers. Base units act by scalars
on the target line, and the universal line isomorphism is the induced frame. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame"]
theorem relativeLineIsomorphism_torsor_and_induced_frame
    (C S : Scheme.{u}) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (hGenus : HodgeAtoms.Stack.GenusZero π)
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C)
    (hFib : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      Nonempty (relativeLineIsomorphismFiber C S π L M (Over.mk s))) :
    let P : Over S := (relativeLineIsomorphismRepresentingData C S π L M).1
    let F := relativeLineIsomorphismFunctor C S π L M
    let G := (abelianSheafToGrpSheaf _).obj (Scheme.Gm S)
    let toUnit (T : Over S) (a : G.obj.obj (op T)) : Γ(T.left, ⊤)ˣ :=
      (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm a
    let M_T (T : Over S) := (Scheme.Modules.pullback (Limits.pullback.fst π T.hom)).obj M.obj
    (∀ x : S, ∃ (U : S.Opens), x ∈ U ∧ Nonempty (Over.mk U.ι ⟶ P)) ∧
    (∃ (τ : Sheaf.Torsor G) (i : τ.sheaf.obj ≅ F)
        (scalar : ∀ T : Over S, G.obj.obj (op T) ≃* Aut (M_T T)),
      (∀ (T : Over S) (a : G.obj.obj (op T)),
        (scalar T a).asIso.hom =
          (M_T T).globalSectionsSmul
            ((Limits.pullback.snd π T.hom).appTop (toUnit T a))) ∧
      (∀ {T U : Over S} (g : U ⟶ T) (a : G.obj.obj (op T)),
        relativeLineIsomorphismReindex C S π M M g (scalar T a).asIso =
          (scalar U (G.obj.map g.op a)).asIso) ∧
      (∀ (T : Over S) (a : G.obj.obj (op T)) (e : τ.sheaf.obj.obj (op T)),
        letI := τ.mulAction (op T)
        i.hom.app (op T) (a • e) = i.hom.app (op T) e ≪≫ (scalar T a).asIso)) ∧
    (∃ (e_univ : relativeLineIsomorphismFiber C S π L M P),
      ∀ (T : Over S) (e : relativeLineIsomorphismFiber C S π L M T),
        ∃! (φ : T ⟶ P),
          relativeLineIsomorphismReindex C S π L M φ e_univ = e) := by
  intro P F G toUnit M_T
  have hP : F.RepresentableBy P := (relativeLineIsomorphismRepresentingData C S π L M).2
  -- The twist `N = L^∨ ⊗ M` detects isomorphisms of the two lines after any base change.
  have htwist : ∀ {X : Scheme.{u}} (f : X ⟶ C),
      Nonempty ((Scheme.Modules.pullback f).obj
          (InvertibleSheaf.tensorProduct (InvertibleSheaf.dual L) M).obj ≅
        (InvertibleSheaf.trivial X).obj) ↔
      Nonempty ((Scheme.Modules.pullback f).obj L.obj ≅ (Scheme.Modules.pullback f).obj M.obj) := by
    intro X f
    have hdual : LineBundleClass.mk (InvertibleSheaf.dual L) = (LineBundleClass.mk L)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← LineBundleClass.mk_tensorProduct]
      exact LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(SheafOfModules.isInvertible C).ι.mapIso (InvertibleSheaf.tensorDualIso L)⟩
    have h1 : LineBundleClass.pullback f
          (LineBundleClass.mk (InvertibleSheaf.tensorProduct (InvertibleSheaf.dual L) M)) =
        (LineBundleClass.pullback f (LineBundleClass.mk L))⁻¹ *
          LineBundleClass.pullback f (LineBundleClass.mk M) := by
      rw [LineBundleClass.mk_tensorProduct, hdual, ← LineBundleClass.pullbackHom_apply,
        map_mul, map_inv, LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply]
    have h2 : Nonempty ((Scheme.Modules.pullback f).obj
          (InvertibleSheaf.tensorProduct (InvertibleSheaf.dual L) M).obj ≅
          (InvertibleSheaf.trivial X).obj) ↔
        LineBundleClass.pullback f
          (LineBundleClass.mk (InvertibleSheaf.tensorProduct (InvertibleSheaf.dual L) M)) = 1 := by
      rw [LineBundleClass.pullback_mk]
      exact (LineBundleClass.mk_eq_mk_iff
        (L := (InvertibleSheaf.pullback f).obj
          (InvertibleSheaf.tensorProduct (InvertibleSheaf.dual L) M))
        (K := InvertibleSheaf.trivial X)).symm
    have h3 : LineBundleClass.pullback f (LineBundleClass.mk L) =
          LineBundleClass.pullback f (LineBundleClass.mk M) ↔
        Nonempty ((Scheme.Modules.pullback f).obj L.obj ≅
          (Scheme.Modules.pullback f).obj M.obj) := by
      rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
      exact LineBundleClass.mk_eq_mk_iff
    rw [h2, h1, inv_mul_eq_one, h3]
  -- Zariski-local sections.
  have hlocal : ∀ x : S, ∃ (U : S.Opens), x ∈ U ∧ Nonempty (Over.mk U.ι ⟶ P) := by
    intro x
    obtain ⟨U, hxU, hU⟩ := HodgeAtoms.genusZero_exists_pullback_iso_unit_of_fiber_trivial π hGenus
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.dual L) M)
      (fun K _ _ s => (htwist (pullback.fst π s)).mpr (hFib K s)) x
    obtain ⟨e⟩ := (htwist (pullback.fst π U.ι)).mp hU
    exact ⟨U, hxU, ⟨hP.homEquiv.symm e⟩⟩
  -- Base units act on the target line by scalars.
  have hscalar : ∀ T : Over S, ∃ scalar : G.obj.obj (op T) ≃* Aut (M_T T),
      ∀ a : G.obj.obj (op T), (scalar a).asIso.hom =
        (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T a)) := by
    intro T
    have hbij : Function.Bijective (pullback.snd π T.hom).appTop :=
      HodgeAtoms.genusZero_app_bijective (pullback.snd π T.hom)
        (HodgeAtoms.Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π T.hom) hGenus) ⊤
    have : SheafOfModules.isInvertible (pullback π T.hom) (M_T T) :=
      ((InvertibleSheaf.pullback (pullback.fst π T.hom)).obj M).property
    have hcancel : ∀ a b : G.obj.obj (op T), a * b = 1 →
        (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T a)) ≫
          (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T b)) = 𝟙 _ := by
      intro a b hab
      have h : (toUnit T b : Γ(T.left, ⊤)) * (toUnit T a : Γ(T.left, ⊤)) = 1 := by
        have hab' : toUnit T a * toUnit T b = 1 :=
          (map_mul (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm a b).symm.trans
            ((congrArg _ hab).trans
              (map_one (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm))
        rw [← Units.val_mul, mul_comm, hab', Units.val_one]
      rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, h, map_one,
        Scheme.Modules.globalSectionsSmul_one]
    let ρ : G.obj.obj (op T) →* Aut (M_T T) :=
      { toFun := fun a => Aut.of
          { hom := (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T a))
            inv := (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T a⁻¹))
            hom_inv_id := hcancel a a⁻¹ (mul_inv_cancel a)
            inv_hom_id := hcancel a⁻¹ a (inv_mul_cancel a) }
        map_one' := by
          apply Aut.ext
          apply Iso.ext
          have h1 : (toUnit T 1 : Γ(T.left, ⊤)) = 1 := by
            have : toUnit T 1 = 1 :=
              map_one (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm
            rw [this, Units.val_one]
          change (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T 1)) = 𝟙 _
          rw [h1, map_one, Scheme.Modules.globalSectionsSmul_one]
        map_mul' := fun a b => by
          apply Aut.ext
          apply Iso.ext
          have h1 : (toUnit T (a * b) : Γ(T.left, ⊤)) =
              (toUnit T a : Γ(T.left, ⊤)) * (toUnit T b : Γ(T.left, ⊤)) := by
            have : toUnit T (a * b) = toUnit T a * toUnit T b :=
              map_mul (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm a b
            rw [this, Units.val_mul]
          change (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T (a * b))) =
            (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T b)) ≫
              (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T a))
          rw [h1, map_mul, Scheme.Modules.globalSectionsSmul_mul] }
    have hρ : Function.Bijective ρ := by
      constructor
      · intro a b hab
        have h1 : (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T a)) =
            (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T b)) :=
          congrArg (fun z : Aut (M_T T) => z.asIso.hom) hab
        have h2 : toUnit T a = toUnit T b :=
          Units.ext (hbij.1 (Scheme.Modules.globalSectionsSmul_injective (M_T T) h1))
        exact (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm.injective h2
      · intro φ
        obtain ⟨r, hr, -⟩ := Scheme.Modules.existsUnique_globalSectionsSmul_eq (M_T T) φ.asIso.hom
        obtain ⟨r', hr', -⟩ := Scheme.Modules.existsUnique_globalSectionsSmul_eq (M_T T) φ.asIso.inv
        obtain ⟨t, ht⟩ := hbij.2 r
        obtain ⟨t', ht'⟩ := hbij.2 r'
        have hrr : r' * r = 1 := by
          apply Scheme.Modules.globalSectionsSmul_injective (M_T T)
          rw [Scheme.Modules.globalSectionsSmul_mul, Scheme.Modules.globalSectionsSmul_one,
            hr, hr', φ.asIso.hom_inv_id]
        have htt : t' * t = 1 := hbij.1 (by rw [map_mul, ht, ht', hrr, map_one])
        let v : Γ(T.left, ⊤)ˣ := ⟨t, t', by rw [mul_comm]; exact htt, htt⟩
        refine ⟨abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)
          (Multiplicative.ofAdd (Additive.ofMul v)), ?_⟩
        apply Aut.ext
        apply Iso.ext
        have hv : toUnit T (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)
            (Multiplicative.ofAdd (Additive.ofMul v))) = v :=
          (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm_apply_apply _
        change (M_T T).globalSectionsSmul ((pullback.snd π T.hom).appTop (toUnit T _)) = φ.asIso.hom
        rw [hv, show (v : Γ(T.left, ⊤)) = t from rfl, ht, hr]
    exact ⟨MulEquiv.ofBijective ρ hρ, fun a => rfl⟩
  choose scalar hsc using hscalar
  -- Restriction of units is pullback of functions.
  have hunit : ∀ {T U : Over S} (g : U ⟶ T) (a : G.obj.obj (op T)),
      (toUnit U (G.obj.map g.op a) : Γ(U.left, ⊤)) =
        g.left.appTop (toUnit T a : Γ(T.left, ⊤)) := by
    intro T U g a
    have h1 := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) g.op
      ((abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm a)
    rw [MulEquiv.apply_symm_apply] at h1
    have h2 := congrArg (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op U)).symm h1
    rw [MulEquiv.symm_apply_apply] at h2
    refine (congrArg Units.val h2).trans ?_
    exact congrArg (fun w => Units.val (Additive.toMul w))
      (Scheme.Gm_map_apply (S := S) g
        (Multiplicative.toAdd ((abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm a)))
  have hcompat : ∀ {T U : Over S} (g : U ⟶ T) (a : G.obj.obj (op T)),
      relativeLineIsomorphismReindex C S π M M g (scalar T a).asIso =
        (scalar U (G.obj.map g.op a)).asIso := by
    intro T U g a
    apply Iso.ext
    refine (relativeLineIsomorphismReindex_globalSectionsSmul C S π M g _ _ (hsc T a)).trans ?_
    refine Eq.trans ?_ (hsc U (G.obj.map g.op a)).symm
    rw [hunit g a]
  -- The relative line-isomorphism functor is a torsor.
  have hsheaf : Presheaf.IsSheaf (Scheme.fpqcTopology.over S) F := by
    have : F.IsRepresentable := hP.isRepresentable
    rw [isSheaf_iff_isSheaf_of_type]
    exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable F
  have hcov : (Scheme.fpqcTopology.over S).CoversTop
      (fun U : {U : Over S // Nonempty (F.obj (op U))} => U.val) := by
    intro W
    choose V hxV hsec using hlocal
    have hV : TopologicalSpace.IsOpenCover (fun x : S => W.hom ⁻¹ᵁ V x) := by
      refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun w _ => ?_)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨W.hom w, hxV (W.hom w)⟩
    let Z : S → Over S := fun x => Over.mk ((W.hom ⁻¹ᵁ V x).ι ≫ W.hom)
    let g : ∀ x, Z x ⟶ W := fun x => Over.homMk (W.hom ⁻¹ᵁ V x).ι rfl
    have h1 : Sieve.ofArrows Z g ∈ (Scheme.fpqcTopology.over S) W := by
      rw [GrothendieckTopology.ofArrows_mem_over_iff]
      exact Scheme.zariskiTopology_le_fpqcTopology _
        (Precoverage.generate_mem_toGrothendieck (W.left.openCoverOfIsOpenCover _ hV).mem₀)
    refine GrothendieckTopology.superset_covering _ ?_ h1
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Y _ ⟨x⟩
    obtain ⟨s⟩ := hsec x
    exact ⟨⟨Over.mk (V x).ι, ⟨hP.homEquiv s⟩⟩,
      ⟨Over.homMk (W.hom ∣_ V x) (morphismRestrict_ι W.hom (V x))⟩⟩
  let act (T : Over S) : MulAction (G.obj.obj (op T)) (F.obj (op T)) :=
    { smul := fun a e =>
        (Iso.trans (e : relativeLineIsomorphismFiber C S π L M T) (scalar T a).asIso :
          relativeLineIsomorphismFiber C S π L M T)
      one_smul := fun e => by
        change Iso.trans (e : relativeLineIsomorphismFiber C S π L M T) (scalar T 1).asIso = e
        rw [map_one]
        exact Iso.trans_refl _
      mul_smul := fun a b e => by
        change Iso.trans (e : relativeLineIsomorphismFiber C S π L M T) (scalar T (a * b)).asIso =
          Iso.trans (Iso.trans (e : relativeLineIsomorphismFiber C S π L M T) (scalar T b).asIso)
            (scalar T a).asIso
        rw [map_mul]
        exact (Iso.trans_assoc _ _ _).symm }
  let τ : Sheaf.Torsor G :=
    { sheaf := ⟨F, hsheaf⟩
      mulAction := fun U => act U.unop
      map_smul := fun U V f a e => by
        change (relativeLineIsomorphismFunctor C S π L M).map f.unop.op
            (Iso.trans (e : relativeLineIsomorphismFiber C S π L M U.unop)
              (scalar U.unop a).asIso) =
          Iso.trans ((relativeLineIsomorphismFunctor C S π L M).map f.unop.op e :
              relativeLineIsomorphismFiber C S π L M V.unop)
            (scalar V.unop (G.obj.map f.unop.op a)).asIso
        refine (relativeLineIsomorphismFunctor_map C S π L M f.unop _).trans ?_
        refine (relativeLineIsomorphismReindex_trans C S π L M M f.unop _ _).trans ?_
        rw [hcompat]
        exact congrArg (fun z : relativeLineIsomorphismFiber C S π L M V.unop =>
          Iso.trans z (scalar V.unop (G.obj.map f.unop.op a)).asIso)
          (relativeLineIsomorphismFunctor_map C S π L M f.unop e).symm
      coversTop := hcov
      bijective := fun U => by
        constructor
        · rintro ⟨a, e⟩ ⟨b, e'⟩ h
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
          dsimp only at h1 h2
          subst h2
          let e₀ : relativeLineIsomorphismFiber C S π L M U.unop := e
          have h3 : Iso.trans e₀ (scalar U.unop a).asIso =
              Iso.trans e₀ (scalar U.unop b).asIso := h1
          have h4 : (scalar U.unop a).asIso = (scalar U.unop b).asIso :=
            (Iso.symm_self_id_assoc e₀ _).symm.trans
              ((congrArg (Iso.trans (Iso.symm e₀)) h3).trans (Iso.symm_self_id_assoc e₀ _))
          exact Prod.ext ((scalar U.unop).injective (Aut.ext h4)) rfl
        · rintro ⟨e', e⟩
          let e₁ : relativeLineIsomorphismFiber C S π L M U.unop := e
          let e₂ : relativeLineIsomorphismFiber C S π L M U.unop := e'
          refine ⟨((scalar U.unop).symm (Aut.of (Iso.trans (Iso.symm e₁) e₂)), e), Prod.ext ?_ rfl⟩
          change Iso.trans e₁ (scalar U.unop ((scalar U.unop).symm
            (Aut.of (Iso.trans (Iso.symm e₁) e₂)))).asIso = e₂
          rw [MulEquiv.apply_symm_apply]
          exact Iso.self_symm_id_assoc e₁ e₂ }
  refine ⟨hlocal, ⟨τ, Iso.refl _, scalar, hsc, hcompat, fun T a e => rfl⟩, ?_⟩
  refine ⟨hP.homEquiv (𝟙 P), fun T e => ?_⟩
  have key : ∀ φ : T ⟶ P,
      relativeLineIsomorphismReindex C S π L M φ (hP.homEquiv (𝟙 P)) = hP.homEquiv φ := by
    intro φ
    exact (relativeLineIsomorphismFunctor_map C S π L M φ _).symm.trans (hP.homEquiv_eq φ).symm
  refine ⟨hP.homEquiv.symm e, ?_, fun ψ hψ => ?_⟩
  · change relativeLineIsomorphismReindex C S π L M (hP.homEquiv.symm e) (hP.homEquiv (𝟙 P)) = e
    rw [key]
    exact hP.homEquiv.apply_symm_apply e
  · exact (Equiv.eq_symm_apply hP.homEquiv).mpr ((key ψ).symm.trans hψ)

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

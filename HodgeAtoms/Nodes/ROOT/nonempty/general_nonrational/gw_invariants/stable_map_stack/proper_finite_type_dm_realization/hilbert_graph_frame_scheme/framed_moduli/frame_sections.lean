module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- A map of index sets carries each basis section of a finite free sheaf to the basis section
with the image index. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.free_congr_basis"]
theorem freeMap_app_freeBasis {X : Scheme.{u}} {I K : Type u} [Finite I] [Finite K]
    (e : I → K) (i : I) :
    (Scheme.Modules.Hom.app (X := X)
        (SheafOfModules.freeMap (R := X.ringCatSheaf) e) ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := X.sheaf) I (op ⊤) i) =
      TauCeti.SheafOfModules.freeBasis (R := X.sheaf) K (op ⊤) (e i) := by
  have h : SheafOfModules.ιFree (R := X.ringCatSheaf) i ≫
      SheafOfModules.freeMap (R := X.ringCatSheaf) e = SheafOfModules.ιFree (e i) :=
    SheafOfModules.ιFree_freeMap (R := X.ringCatSheaf) e i
  have h' := congrArg (fun g => (g.val.app (op ⊤)).hom (1 : Γ(X, ⊤))) h
  exact (congrArg (Scheme.Modules.Hom.app (X := X)
      (SheafOfModules.freeMap (R := X.ringCatSheaf) e) ⊤)
    (TauCeti.SheafOfModules.freeBasis_apply (R := X.sheaf) I (op ⊤) i)).trans
      (h'.trans (TauCeti.SheafOfModules.freeBasis_apply (R := X.sheaf) K (op ⊤) (e i)).symm)

/-- The inverse of the identification `t^* 𝒪^I ≅ 𝒪^I` carries a basis section to the pullback
of the same basis section. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_free_basis"]
theorem pullbackObjFreeIso_inv_app_freeBasis {T W : Scheme.{u}} (t : T ⟶ W) {I : Type u}
    [Finite I] (i : I) :
    (Scheme.Modules.Hom.app (X := T)
        (SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom I).inv ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := T.sheaf) I (op ⊤) i) =
      t.pullbackSections (SheafOfModules.free (R := W.ringCatSheaf) I) ⊤
        (TauCeti.SheafOfModules.freeBasis (R := W.sheaf) I (op ⊤) i) := by
  have h := Scheme.Modules.ιFree_pullbackObjFreeIso_inv t i
  have h1 : (Scheme.Modules.pullbackObjUnitIso t).inv.app ⊤ (1 : Γ(T, ⊤)) =
      t.pullbackSections (SheafOfModules.unit W.ringCatSheaf) ⊤ (1 : Γ(W, ⊤)) := by
    have h2 : (Scheme.Modules.pullbackObjUnitIso t).hom.app ⊤
        (t.pullbackSections (SheafOfModules.unit W.ringCatSheaf) ⊤ (1 : Γ(W, ⊤))) =
          (1 : Γ(T, ⊤)) := by
      have h3 := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε t ⊤ (1 : Γ(W, ⊤))
      simp only [Scheme.Modules.sectionsFunctor_ε, map_one] at h3
      exact h3
    have h4 := congrArg ((Scheme.Modules.pullbackObjUnitIso t).inv.app ⊤) h2
    rw [← h4]
    exact congrArg (fun g => (Scheme.Modules.Hom.app g ⊤)
      (t.pullbackSections (SheafOfModules.unit W.ringCatSheaf) ⊤ (1 : Γ(W, ⊤))))
      (Scheme.Modules.pullbackObjUnitIso t).hom_inv_id
  have h5 := congrArg (fun g => (g.val.app (op ⊤)).hom (1 : Γ(T, ⊤))) h
  refine (congrArg (Scheme.Modules.Hom.app (X := T)
      (SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom I).inv ⊤)
    (TauCeti.SheafOfModules.freeBasis_apply (R := T.sheaf) I (op ⊤) i)).trans (h5.trans ?_)
  refine Eq.trans ?_ (congrArg (t.pullbackSections
    (SheafOfModules.free (R := W.ringCatSheaf) I) ⊤)
    (TauCeti.SheafOfModules.freeBasis_apply (R := W.sheaf) I (op ⊤) i)).symm
  change ((Scheme.Modules.pullback t).map (SheafOfModules.ιFree i)).app ⊤
      ((Scheme.Modules.pullbackObjUnitIso t).inv.app ⊤ (1 : Γ(T, ⊤))) = _
  rw [h1]
  exact t.pullbackSections_naturality _ ⊤ (SheafOfModules.ιFree i) (1 : Γ(W, ⊤))

/-- The frame obtained from a coordinate frame on the target of `q` by base change and a line
morphism `ψ` sends each basis section to `ψ` of the pulled-back coordinate section. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_basis"]
theorem baseChangeFrame_app_freeBasis {C Sc T Q W : Scheme.{0}}
    (pr : T ⟶ C) (p : C ⟶ Q) (q : Q ⟶ W) (πT : T ⟶ Sc) (t : Sc ⟶ W)
    (sq : CommSq (pr ≫ p) πT q t) (O : Q.Modules) (G : T.Modules) {m : ℕ}
    (coords : SheafOfModules.free (R := W.ringCatSheaf) (Fin m) ≅
      (Scheme.Modules.pushforward q).obj O)
    (ψ : (Scheme.Modules.pullback pr).obj ((Scheme.Modules.pullback p).obj O) ⟶ G)
    (frame : SheafOfModules.free (R := Sc.ringCatSheaf) (Fin m) ⟶
      (Scheme.Modules.pushforward πT).obj G)
    (hframe : frame =
      (SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom (Fin m)).inv ≫
        (Scheme.Modules.pullback t).map coords.hom ≫
        (Scheme.Modules.pushforwardBaseChange sq).app O ≫
        (Scheme.Modules.pushforward πT).map
          ((Scheme.Modules.pullbackComp pr p).inv.app O ≫ ψ))
    (k : Fin m) :
    (Scheme.Modules.Hom.app (X := Sc) frame ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := Sc.sheaf) (Fin m) (op ⊤) k) =
      (Scheme.Modules.Hom.app (X := T) ψ ⊤)
        (pr.pullbackSectionsLE ((Scheme.Modules.pullback p).obj O) ⊤ ⊤ le_rfl
          (p.pullbackSectionsLE O ⊤ ⊤ le_rfl
            ((Scheme.Modules.Hom.app (X := W) coords.hom ⊤)
              (TauCeti.SheafOfModules.freeBasis (R := W.sheaf) (Fin m) (op ⊤) k)))) := by
  subst hframe
  set x : Γ((Scheme.Modules.pushforward q).obj O, ⊤) :=
    (Scheme.Modules.Hom.app (X := W) coords.hom ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := W.sheaf) (Fin m) (op ⊤) k) with hx
  have h1 := pullbackObjFreeIso_inv_app_freeBasis t (I := Fin m) k
  have h2 : ((Scheme.Modules.pullback t).map coords.hom).app ⊤
      (t.pullbackSections (SheafOfModules.free (R := W.ringCatSheaf) (Fin m)) ⊤
        (TauCeti.SheafOfModules.freeBasis (R := W.sheaf) (Fin m) (op ⊤) k)) =
      t.pullbackSectionsLE ((Scheme.Modules.pushforward q).obj O) ⊤ ⊤ le_rfl x :=
    (t.pullbackSections_naturality _ ⊤ coords.hom _).trans
      (Scheme.Hom.pullbackSectionsLE_top t _ x).symm
  have h3 := Scheme.Modules.pushforwardBaseChange_app_app_pullbackSectionsLE sq O ⊤ ⊤ le_rfl x
  have h4 := Scheme.Hom.pullbackSectionsLE_comp (f := pr) (g := p) (M := O) (U := ⊤) (V := ⊤)
    (hV := le_rfl) (W := ⊤) (hW := le_rfl) (s := x)
  change (Scheme.Modules.Hom.app (X := T) ((Scheme.Modules.pullbackComp pr p).inv.app O ≫ ψ) ⊤)
    (((Scheme.Modules.pushforwardBaseChange sq).app O).app ⊤
      (((Scheme.Modules.pullback t).map coords.hom).app ⊤
        ((Scheme.Modules.Hom.app (X := Sc)
          (SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom (Fin m)).inv ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := Sc.sheaf) (Fin m) (op ⊤) k)))) = _
  rw [h1, h2]
  erw [h3]
  exact congrArg (Scheme.Modules.Hom.app (X := T) ψ ⊤) h4

/-- The identity comparison of pullback sends the pullback of a global section along the identity
back to the section. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_id_section"]
theorem pullbackId_app_pullbackSectionsLE {X : Scheme.{u}} (M : X.Modules) (y : Γ(M, ⊤)) :
    (Scheme.Modules.Hom.app (X := X) ((Scheme.Modules.pullbackId X).hom.app M) ⊤)
      ((𝟙 X : X ⟶ X).pullbackSectionsLE M ⊤ ⊤ le_rfl y) = y := by
  rw [Scheme.Hom.pullbackSectionsLE_top]
  exact Scheme.Hom.pullbackSections_id M ⊤ y

/-- The composition comparison of pullbacks sends the iterated pullback of a global
section to its pullback along the composite. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_comp_section_hom"]
theorem pullbackComp_hom_app_pullbackSectionsLE {X Y Z : Scheme.{u}}
    (f : Z ⟶ Y) (g : Y ⟶ X) (M : X.Modules) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤
      (f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) ⊤ ⊤ (by simp)
        (g.pullbackSectionsLE M ⊤ ⊤ le_rfl s)) =
      (f ≫ g).pullbackSectionsLE M ⊤ ⊤ le_rfl s := by
  refine Eq.trans ?_ (Scheme.Hom.pullbackSectionsLE_top (f ≫ g) M s).symm
  refine Eq.trans (congrArg (fun t => ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤
    (f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) ⊤ ⊤ (by simp) t))
    (Scheme.Hom.pullbackSectionsLE_top g M s)) ?_
  refine Eq.trans (congrArg (((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤)
    (Scheme.Hom.pullbackSectionsLE_top f ((Scheme.Modules.pullback g).obj M)
      (Scheme.Hom.pullbackSections g M ⊤ s))) ?_
  have hinv := Scheme.Hom.pullbackSections_comp (g := g) (M := M) (U := ⊤) (f := f) s
  have happly := congrArg (((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤) hinv.symm
  have hid := congrArg
    (fun (φ : (Scheme.Modules.pullback (f ≫ g)).obj M ⟶
        (Scheme.Modules.pullback (f ≫ g)).obj M) =>
      φ.app ⊤ (Scheme.Hom.pullbackSections (f ≫ g) M ⊤ s))
    ((Scheme.Modules.pullbackComp f g).app M).inv_hom_id
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at hid
  exact happly.trans hid

/-- The inverse composition comparison of pullbacks sends the pullback of a global
section along the composite to the iterated pullback. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_comp_section_inv"]
theorem pullbackComp_inv_app_pullbackSectionsLE {X Y Z : Scheme.{u}}
    (f : Z ⟶ Y) (g : Y ⟶ X) (M : X.Modules) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ⊤
      ((f ≫ g).pullbackSectionsLE M ⊤ ⊤ le_rfl s) =
      f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) ⊤ ⊤ (by simp)
        (g.pullbackSectionsLE M ⊤ ⊤ le_rfl s) := by
  rw [Scheme.Hom.pullbackSectionsLE_top]
  refine Eq.trans (Scheme.Hom.pullbackSections_comp g M ⊤ f s) ?_
  exact (Scheme.Hom.pullbackSectionsLE_top f ((Scheme.Modules.pullback g).obj M)
    (Scheme.Hom.pullbackSections g M ⊤ s)).symm.trans
    (congrArg (⇑(f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) ⊤ ⊤ (by simp)))
      (Scheme.Hom.pullbackSectionsLE_top g M s).symm)

/-- The pullback congruence along an equality of scheme morphisms sends the pulled-back
global section along the first morphism to the pullback along the second. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_congr_section_hom"]
theorem pullbackCongr_hom_app_pullbackSectionsLE {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Y.Modules) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackCongr h).hom.app M).app ⊤
      (f.pullbackSectionsLE M ⊤ ⊤ le_rfl s) =
      g.pullbackSectionsLE M ⊤ ⊤ le_rfl s :=
  Scheme.Hom.pullbackSectionsLE_congr f M ⊤ ⊤ le_rfl h s

/-- The inverse pullback congruence along an equality of scheme morphisms sends the
pulled-back global section along the second morphism to the pullback along the first. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_congr_section_inv"]
theorem pullbackCongr_inv_app_pullbackSectionsLE {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Y.Modules) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackCongr h).inv.app M).app ⊤
      (g.pullbackSectionsLE M ⊤ ⊤ le_rfl s) =
      f.pullbackSectionsLE M ⊤ ⊤ le_rfl s := by
  rw [← Scheme.Hom.pullbackSectionsLE_congr f M ⊤ ⊤ le_rfl h s]
  have h2 := congrArg
    (fun φ => φ.app ⊤ (f.pullbackSectionsLE M ⊤ ⊤ le_rfl s))
    (Iso.hom_inv_id ((Scheme.Modules.pullbackCongr h).app M))
  rw [Scheme.Modules.Hom.comp_app] at h2
  simpa only [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Iso.app_hom,
    CategoryTheory.Iso.app_inv, Scheme.Modules.Hom.id_app,
    CategoryTheory.ConcreteCategory.id_apply] using h2

/-- The equality comparison morphism of modules acts on global sections as transport
along the equality of section types. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.eq_to_hom_section_cast"]
theorem eqToHom_app_top_cast {X : Scheme.{u}} {M N : X.Modules} (h : M = N)
    (s : Γ(M, ⊤)) :
    (eqToHom h).app ⊤ s = cast (congrArg (fun K : X.Modules => ↥Γ(K, ⊤)) h) s := by
  cases h
  rfl

/-- Transport of a global section along an equality of modules commutes with pulling
the section back along a scheme morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cast_pullback_sections"]
theorem cast_pullbackSectionsLE {X Y : Scheme.{u}} (f : X ⟶ Y) {M N : Y.Modules}
    (h : M = N) (s : Γ(M, ⊤)) :
    f.pullbackSectionsLE N ⊤ ⊤ le_rfl
        (cast (congrArg (fun K : Y.Modules => ↥Γ(K, ⊤)) h) s) =
      cast (congrArg (fun K : X.Modules => ↥Γ(K, ⊤))
          (congrArg (Scheme.Modules.pullback f).obj h))
        (f.pullbackSectionsLE M ⊤ ⊤ le_rfl s) := by
  cases h
  rfl

/-- The equality comparison morphism acts on a transported global section as transport
along the composite equality. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.eq_to_hom_app_cast"]
theorem eqToHom_app_cast {X : Scheme.{u}} {M N P : X.Modules} (h1 : M = N)
    (h2 : N = P) (s : Γ(M, ⊤)) :
    (eqToHom h2).app ⊤ (cast (congrArg (fun K : X.Modules => ↥Γ(K, ⊤)) h1) s) =
      cast (congrArg (fun K : X.Modules => ↥Γ(K, ⊤)) (h1.trans h2)) s := by
  cases h1
  cases h2
  rfl

/-- Pulling a global section back along a scheme morphism commutes with applying a
morphism of modules on global sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_sections_map_top"]
theorem pullbackSectionsLE_map_top {X Y : Scheme.{u}} (f : X ⟶ Y) {M N : Y.Modules}
    (φ : M ⟶ N) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).map φ).app ⊤
      (f.pullbackSectionsLE M ⊤ ⊤ le_rfl s) =
      f.pullbackSectionsLE N ⊤ ⊤ le_rfl (φ.app ⊤ s) := by
  simp only [Scheme.Hom.pullbackSectionsLE_top]
  exact f.pullbackSections_naturality M ⊤ φ s

end HodgeAtoms.HilbertGraph

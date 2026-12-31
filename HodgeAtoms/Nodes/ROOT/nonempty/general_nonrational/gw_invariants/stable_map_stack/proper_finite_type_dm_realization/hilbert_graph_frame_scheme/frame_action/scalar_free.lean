module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.polarization_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.scalar_transport

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

variable {B : Scheme.{0}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- An automorphism of a marked map whose curve component is the identity is the identity. -/
theorem markedMap_aut_eq_one_of_curve {T S X : Scheme.{0}} {sX : X ⟶ S} {sT : T ⟶ S}
    (v : MarkedMapObject sX sT n) (a : Aut v)
    (h : a.asIso.inv.iso.hom.hom.curve.hom = 𝟙 v.of.obj.curve.total) : a = 1 := by
  have h1 : a.asIso.inv.iso.hom = 𝟙 v.of :=
    ObjectProperty.hom_ext _ (PrestableMap.hom_ext (PointedPrestableFamily.hom_ext h))
  have h2 : a.asIso.inv = 𝟙 v := CategoryTheory.Core.hom_ext h1
  have h3 : a.asIso.hom = 𝟙 v := (Category.comp_id _).symm.trans
    ((congrArg (fun k => a.asIso.hom ≫ k) h2.symm).trans a.asIso.hom_inv_id)
  exact Aut.ext (Iso.ext h3)

/-- An automorphism of a stable map acting on the polarized direct image through a scalar is the
identity. -/
theorem markedMap_aut_eq_one_of_scalar (S : Over B) (v : MarkedMapObject Y.hom S.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback
          (p_C ≫ (v.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
    (a : Aut v) (x : (Γ(S.left, ⊤))ˣ)
    (ha : (markedTransport pol S v v a.asIso.hom).hom =
      globalSectionsSmul ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)
        (x : Γ(S.left, ⊤))) : a = 1 := by
  refine markedMap_aut_eq_one_of_curve v a ?_
  have F := markedMapHom_cartesian a.asIso.hom
  have hinv : a.asIso.inv = Groupoid.inv a.asIso.hom := by
    rw [Groupoid.inv_eq_inv]
    exact (IsIso.Iso.inv_hom a.asIso).symm
  have hc : a.asIso.hom.iso.inv.hom.curve.hom = a.asIso.inv.iso.hom.hom.curve.hom := by
    rw [hinv]
    rfl
  have h := frameComparison_eq_markedTransport (pol := pol) v v a.asIso
    a.asIso.hom.iso.inv.hom.curve.hom hc F.1 F.2.1 F.2.2.1 F.2.2.2
  rw [← hc]
  let y : (Γ(v.of.obj.curve.total, ⊤))ˣ :=
    Units.map (v.of.obj.curve.toBase.appTop.hom : Γ(S.left, ⊤) →* _) x⁻¹
  have hy : (y : Γ(v.of.obj.curve.total, ⊤)) =
      v.of.obj.curve.toBase.appTop ((x⁻¹ : (Γ(S.left, ⊤))ˣ) : Γ(S.left, ⊤)) := rfl
  let β := (pol.pullbackIso (𝟙 S) v v a.asIso.hom.iso.inv.hom.curve.hom F.1 F.2.1 F.2.2.1).hom.hom
  have hβ : IsIso β := inferInstance
  have hs : IsIso (globalSectionsSmul (pol.sheaf S v).obj (y : Γ(v.of.obj.curve.total, ⊤))) :=
    isIso_globalSectionsSmul_units _ y
  have hcomp : IsIso
      (β ≫ globalSectionsSmul (pol.sheaf S v).obj (y : Γ(v.of.obj.curve.total, ⊤))) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hβ hs
  refine @polarization_eq_id_of_pushforward_action B Y H hH n d hd pol S v v_stable v_deg
    a.asIso.hom.iso.inv.hom.curve.hom F.2.2.2
    (β ≫ globalSectionsSmul (pol.sheaf S v).obj (y : Γ(v.of.obj.curve.total, ⊤))) hcomp ?_
  refine (pushforward_transport_post v.of.obj.curve.toBase _ F.2.2.2 β _).trans ?_
  refine (congrArg (fun k => k ≫ _) (h.trans ha)).trans ?_
  rw [hy]
  refine (congrArg (fun k => _ ≫ k) (pushforward_map_globalSectionsSmul _ _ _)).trans ?_
  refine (globalSectionsSmul_mul ..).symm.trans ?_
  exact (congrArg (globalSectionsSmul _) (Units.inv_mul x)).trans (globalSectionsSmul_one _)

end HodgeAtoms.Stack

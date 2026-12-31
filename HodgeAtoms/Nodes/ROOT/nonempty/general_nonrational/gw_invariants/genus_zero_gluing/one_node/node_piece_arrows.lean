module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A₁ B₁ : MarkedCurveFamily S n₁}
  {A₂ B₂ : MarkedCurveFamily S n₂} {A B : MarkedCurveFamily S k}


theorem OneNodeCurveGlued.pieceArrows {X₁ Y₁ : Family n₁ S} {X₂ Y₂ : Family n₂ S}
    {X Y : Family k S}
    (G : OneNodeCurveGlued i₁ i₂ e (familyOf X₁) (familyOf X₂) (familyOf X))
    (H : OneNodeCurveGlued i₁ i₂ e (familyOf Y₁) (familyOf Y₂) (familyOf Y))
    (b : X ⟶ Y) (φ : (familyOf X).space.left.obj ≅ (familyOf Y).space.left.obj)
    (hb : φ.hom = (familyHom b).left.hom)
    (src : IsPullback ((familyOf X₁).marking i₁).hom ((familyOf X₂).marking i₂).hom G.left.left.hom G.right.left.hom)
    (tgt : IsPullback ((familyOf Y₁).marking i₁).hom ((familyOf Y₂).marking i₂).hom H.left.left.hom H.right.left.hom)
    (fw : ∃ (l : (familyOf X₁).space.left.obj ⟶ (familyOf Y₁).space.left.obj) (r : (familyOf X₂).space.left.obj ⟶ (familyOf Y₂).space.left.obj),
      G.left.left.hom ≫ φ.hom = l ≫ H.left.left.hom ∧ G.right.left.hom ≫ φ.hom = r ≫ H.right.left.hom)
    (bw : ∃ (l : (familyOf Y₁).space.left.obj ⟶ (familyOf X₁).space.left.obj) (r : (familyOf Y₂).space.left.obj ⟶ (familyOf X₂).space.left.obj),
      H.left.left.hom ≫ φ.inv = l ≫ G.left.left.hom ∧ H.right.left.hom ≫ φ.inv = r ≫ G.right.left.hom) :
    ∃ (l : X₁ ⟶ Y₁) (r : X₂ ⟶ Y₂),
      G.left.left.hom ≫ (familyHom b).left.hom = (familyHom l).left.hom ≫ H.left.left.hom ∧
      G.right.left.hom ≫ (familyHom b).left.hom = (familyHom r).left.hom ≫ H.right.left.hom := by
  obtain ⟨l,r,hl,hr⟩ := fw
  obtain ⟨l',r',hl',hr'⟩ := bw
  obtain ⟨gl,gr⟩ := G.mono_legs
  obtain ⟨tl,tr⟩ := H.mono_legs
  let L : (familyOf X₁).space.left.obj ≅ (familyOf Y₁).space.left.obj :=
    ⟨l, l', by
      apply (cancel_mono G.left.left.hom).mp
      rw [Category.assoc, ← hl', ← Category.assoc, ← hl, Category.assoc, φ.hom_inv_id,
        Category.comp_id, Category.id_comp], by
      apply (cancel_mono H.left.left.hom).mp
      rw [Category.assoc, ← hl, ← Category.assoc, ← hl', Category.assoc, φ.inv_hom_id,
        Category.comp_id, Category.id_comp]⟩
  let R : (familyOf X₂).space.left.obj ≅ (familyOf Y₂).space.left.obj :=
    ⟨r, r', by
      apply (cancel_mono G.right.left.hom).mp
      rw [Category.assoc, ← hr', ← Category.assoc, ← hr, Category.assoc, φ.hom_inv_id,
        Category.comp_id, Category.id_comp], by
      apply (cancel_mono H.right.left.hom).mp
      rw [Category.assoc, ← hr, ← Category.assoc, ← hr', Category.assoc, φ.inv_hom_id,
        Category.comp_id, Category.id_comp]⟩
  obtain ⟨ψ, hψ, hbase, hm⟩ := exists_total_iso_of_familyHom b
  rw [hψ, ← hb] at hbase hm
  have wl : l ≫ (familyOf Y₁).space.hom.hom = (familyOf X₁).space.hom.hom := by
    have h : H.left.left.hom ≫ (familyOf Y).space.hom.hom = (familyOf Y₁).space.hom.hom :=
      congrArg (fun m => m.hom) (Over.w H.left)
    rw [← h, ← Category.assoc, ← hl, Category.assoc, hbase]
    exact congrArg (fun m => m.hom) (Over.w G.left)
  have wr : r ≫ (familyOf Y₂).space.hom.hom = (familyOf X₂).space.hom.hom := by
    have h : H.right.left.hom ≫ (familyOf Y).space.hom.hom = (familyOf Y₂).space.hom.hom :=
      congrArg (fun m => m.hom) (Over.w H.right)
    rw [← h, ← Category.assoc, ← hr, Category.assoc, hbase]
    exact congrArg (fun m => m.hom) (Over.w G.right)
  let a := ((familyOf X₁).marking i₁).hom ≫ l
  let c := ((familyOf X₂).marking i₂).hom ≫ r
  have comm : a ≫ H.left.left.hom = c ≫ H.right.left.hom := by
    unfold a c
    rw [Category.assoc, Category.assoc, ← hl, ← hr, ← Category.assoc, src.w, Category.assoc]
  have h₁ := tgt.lift_fst a c comm
  have h₂ := tgt.lift_snd a c comm
  have sec {n : ℕ} (Z : MarkedCurveFamily S n) (i : Fin n) :
      (Z.marking i).hom ≫ Z.space.hom.hom = 𝟙 _ :=
    congrArg (fun m => m.hom) (Z.marking_comp_hom i)
  have hid : tgt.lift a c comm = 𝟙 _ := by
    calc
      _ = tgt.lift a c comm ≫ ((familyOf Y₁).marking i₁).hom ≫ (familyOf Y₁).space.hom.hom := by
        rw [sec, Category.comp_id]
      _ = _ := by rw [← Category.assoc, h₁]; unfold a; rw [Category.assoc, wl, sec]
  rw [hid, Category.id_comp] at h₁ h₂
  have ml : ∀ i, ((familyOf X₁).marking i).hom ≫ l = ((familyOf Y₁).marking i).hom := by
    intro i
    by_cases hi : i = i₁
    · subst i; exact h₁.symm
    apply (cancel_mono H.left.left.hom).mp
    rw [Category.assoc, ← hl, ← Category.assoc]
    exact (congrArg (fun m => m.hom) (G.left_mark ⟨i,hi⟩) |> fun h =>
      (congrArg (· ≫ φ.hom) h).trans ((hm _).trans
        (congrArg (fun m => m.hom) (H.left_mark ⟨i,hi⟩)).symm))
  have mr : ∀ i, ((familyOf X₂).marking i).hom ≫ r = ((familyOf Y₂).marking i).hom := by
    intro i
    by_cases hi : i = i₂
    · subst i; exact h₂.symm
    apply (cancel_mono H.right.left.hom).mp
    rw [Category.assoc, ← hr, ← Category.assoc]
    exact (congrArg (fun m => m.hom) (G.right_mark ⟨i,hi⟩) |> fun h =>
      (congrArg (· ≫ φ.hom) h).trans ((hm _).trans
        (congrArg (fun m => m.hom) (H.right_mark ⟨i,hi⟩)).symm))
  obtain ⟨l₀,el⟩ := exists_familyHom_of_total_iso (A := X₁) (B := Y₁) L wl ml
  obtain ⟨r₀,er⟩ := exists_familyHom_of_total_iso (A := X₂) (B := Y₂) R wr mr
  refine ⟨l₀,r₀,?_⟩
  rw [el, er, ← hb]
  exact ⟨hl,hr⟩

end HodgeAtoms

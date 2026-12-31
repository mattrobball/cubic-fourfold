module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens

namespace HodgeAtoms

set_option maxHeartbeats 4000000 in
/-- The evaluated algebraic transitions satisfy the vector-bundle cocycle identity. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.transition_cocycle"]
theorem generalAnalyticLineBundle_transition_cocycle
    {K : Type} [Field K] (Y : Over (Spec ↧K)) (M : Y.left.Modules)
    (t : TauCeti.SheafOfModules.LocalTrivializations M)
    (g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ)
    (hg : ∀ i j,
      M.presheaf.map (infLELeft (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator M (t.iso i)) =
        (g i j : Γ(Y.left, t.X i ⊓ t.X j)) •
          M.presheaf.map (infLERight (t.X i) (t.X j)).op
            (Scheme.Modules.trivializationGenerator M (t.iso j)))
    (i j k : t.I) (z : Point K Y)
    (hz : z ∈ Point.overOpen (t.X i) ∩ Point.overOpen (t.X j) ∩
      Point.overOpen (t.X k)) :
    Point.evaluate (t.X j ⊓ t.X k) (g j k) z *
        Point.evaluate (t.X i ⊓ t.X j) (g i j) z =
      Point.evaluate (t.X i ⊓ t.X k) (g i k) z := by
  classical
  -- Triple overlap of the three trivializing opens.
  let W : Y.left.Opens := (t.X i ⊓ t.X j) ⊓ t.X k
  have hWij : W ≤ t.X i ⊓ t.X j := inf_le_left
  have hWjk : W ≤ t.X j ⊓ t.X k :=
    le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have hWik : W ≤ t.X i ⊓ t.X k :=
    le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hzW : z.underlying ∈ W := by
    rcases hz with ⟨⟨hzi, hzj⟩, hzk⟩
    change z.underlying ∈ t.X i at hzi
    change z.underlying ∈ t.X j at hzj
    change z.underlying ∈ t.X k at hzk
    exact ⟨⟨hzi, hzj⟩, hzk⟩
  have hzOpen : z ∈ Point.overOpen W := by
    change z.underlying ∈ W
    exact hzW
  -- Restriction of a regular function, and of a section of M.
  let res {U V : Y.left.Opens} (h : V ≤ U) (s : Γ(Y.left, U)) : Γ(Y.left, V) :=
    Y.left.presheaf.map (homOfLE h).op s
  let resM {U V : Y.left.Opens} (h : V ≤ U) (s : Γ(M, U)) : Γ(M, V) :=
    M.presheaf.map (homOfLE h).op s
  -- Restrict the three frame-change equations down to W.
  have hgi :
      resM (hWij.trans (inf_le_left : t.X i ⊓ t.X j ≤ t.X i))
          (Scheme.Modules.trivializationGenerator M (t.iso i)) =
        res hWij ↑(g i j) •
          resM (hWij.trans (inf_le_right : t.X i ⊓ t.X j ≤ t.X j))
            (Scheme.Modules.trivializationGenerator M (t.iso j)) := by
    have hL :
        resM (hWij.trans (inf_le_left : t.X i ⊓ t.X j ≤ t.X i))
            (Scheme.Modules.trivializationGenerator M (t.iso i)) =
          M.presheaf.map (homOfLE hWij).op
            (M.presheaf.map (infLELeft (t.X i) (t.X j)).op
              (Scheme.Modules.trivializationGenerator M (t.iso i))) := by
      dsimp only [resM]
      rw [← Functor.map_comp_apply, ← op_comp]
      simp only [infLELeft, homOfLE_comp]
    have hR :
        resM (hWij.trans (inf_le_right : t.X i ⊓ t.X j ≤ t.X j))
            (Scheme.Modules.trivializationGenerator M (t.iso j)) =
          M.presheaf.map (homOfLE hWij).op
            (M.presheaf.map (infLERight (t.X i) (t.X j)).op
              (Scheme.Modules.trivializationGenerator M (t.iso j))) := by
      dsimp only [resM]
      rw [← Functor.map_comp_apply, ← op_comp]
      simp only [infLERight, homOfLE_comp]
    have happ := congrArg (M.presheaf.map (homOfLE hWij).op) (hg i j)
    have hsmul := Scheme.Modules.map_smul M (homOfLE hWij) (↑(g i j))
      (M.presheaf.map (infLERight (t.X i) (t.X j)).op
        (Scheme.Modules.trivializationGenerator M (t.iso j)))
    have hscalar : res hWij ↑(g i j) =
        Y.left.presheaf.map (homOfLE hWij).op ↑(g i j) := rfl
    exact hL.trans (happ.trans (hsmul.trans (by rw [← hscalar, hR])))
  have hgj :
      resM (hWjk.trans (inf_le_left : t.X j ⊓ t.X k ≤ t.X j))
          (Scheme.Modules.trivializationGenerator M (t.iso j)) =
        res hWjk ↑(g j k) •
          resM (hWjk.trans (inf_le_right : t.X j ⊓ t.X k ≤ t.X k))
            (Scheme.Modules.trivializationGenerator M (t.iso k)) := by
    have hL :
        resM (hWjk.trans (inf_le_left : t.X j ⊓ t.X k ≤ t.X j))
            (Scheme.Modules.trivializationGenerator M (t.iso j)) =
          M.presheaf.map (homOfLE hWjk).op
            (M.presheaf.map (infLELeft (t.X j) (t.X k)).op
              (Scheme.Modules.trivializationGenerator M (t.iso j))) := by
      dsimp only [resM]
      rw [← Functor.map_comp_apply, ← op_comp]
      simp only [infLELeft, homOfLE_comp]
    have hR :
        resM (hWjk.trans (inf_le_right : t.X j ⊓ t.X k ≤ t.X k))
            (Scheme.Modules.trivializationGenerator M (t.iso k)) =
          M.presheaf.map (homOfLE hWjk).op
            (M.presheaf.map (infLERight (t.X j) (t.X k)).op
              (Scheme.Modules.trivializationGenerator M (t.iso k))) := by
      dsimp only [resM]
      rw [← Functor.map_comp_apply, ← op_comp]
      simp only [infLERight, homOfLE_comp]
    have happ := congrArg (M.presheaf.map (homOfLE hWjk).op) (hg j k)
    have hsmul := Scheme.Modules.map_smul M (homOfLE hWjk) (↑(g j k))
      (M.presheaf.map (infLERight (t.X j) (t.X k)).op
        (Scheme.Modules.trivializationGenerator M (t.iso k)))
    have hscalar : res hWjk ↑(g j k) =
        Y.left.presheaf.map (homOfLE hWjk).op ↑(g j k) := rfl
    exact hL.trans (happ.trans (hsmul.trans (by rw [← hscalar, hR])))
  have hgk :
      resM (hWik.trans (inf_le_left : t.X i ⊓ t.X k ≤ t.X i))
          (Scheme.Modules.trivializationGenerator M (t.iso i)) =
        res hWik ↑(g i k) •
          resM (hWik.trans (inf_le_right : t.X i ⊓ t.X k ≤ t.X k))
            (Scheme.Modules.trivializationGenerator M (t.iso k)) := by
    have hL :
        resM (hWik.trans (inf_le_left : t.X i ⊓ t.X k ≤ t.X i))
            (Scheme.Modules.trivializationGenerator M (t.iso i)) =
          M.presheaf.map (homOfLE hWik).op
            (M.presheaf.map (infLELeft (t.X i) (t.X k)).op
              (Scheme.Modules.trivializationGenerator M (t.iso i))) := by
      dsimp only [resM]
      rw [← Functor.map_comp_apply, ← op_comp]
      simp only [infLELeft, homOfLE_comp]
    have hR :
        resM (hWik.trans (inf_le_right : t.X i ⊓ t.X k ≤ t.X k))
            (Scheme.Modules.trivializationGenerator M (t.iso k)) =
          M.presheaf.map (homOfLE hWik).op
            (M.presheaf.map (infLERight (t.X i) (t.X k)).op
              (Scheme.Modules.trivializationGenerator M (t.iso k))) := by
      dsimp only [resM]
      rw [← Functor.map_comp_apply, ← op_comp]
      simp only [infLERight, homOfLE_comp]
    have happ := congrArg (M.presheaf.map (homOfLE hWik).op) (hg i k)
    have hsmul := Scheme.Modules.map_smul M (homOfLE hWik) (↑(g i k))
      (M.presheaf.map (infLERight (t.X i) (t.X k)).op
        (Scheme.Modules.trivializationGenerator M (t.iso k)))
    have hscalar : res hWik ↑(g i k) =
        Y.left.presheaf.map (homOfLE hWik).op ↑(g i k) := rfl
    exact hL.trans (happ.trans (hsmul.trans (by rw [← hscalar, hR])))
  -- On W the two expressions for the i-frame are the same multiple of the k-frame,
  -- so the restricted transition units multiply.
  have hmul : res hWij ↑(g i j) * res hWjk ↑(g j k) = res hWik ↑(g i k) := by
    have hsj :
        resM (hWij.trans (inf_le_right : t.X i ⊓ t.X j ≤ t.X j))
            (Scheme.Modules.trivializationGenerator M (t.iso j)) =
          resM (hWjk.trans (inf_le_left : t.X j ⊓ t.X k ≤ t.X j))
            (Scheme.Modules.trivializationGenerator M (t.iso j)) := rfl
    have hsi :
        resM (hWij.trans (inf_le_left : t.X i ⊓ t.X j ≤ t.X i))
            (Scheme.Modules.trivializationGenerator M (t.iso i)) =
          resM (hWik.trans (inf_le_left : t.X i ⊓ t.X k ≤ t.X i))
            (Scheme.Modules.trivializationGenerator M (t.iso i)) := rfl
    have hsk :
        resM (hWjk.trans (inf_le_right : t.X j ⊓ t.X k ≤ t.X k))
            (Scheme.Modules.trivializationGenerator M (t.iso k)) =
          resM (hWik.trans (inf_le_right : t.X i ⊓ t.X k ≤ t.X k))
            (Scheme.Modules.trivializationGenerator M (t.iso k)) := rfl
    have hprod :
        resM (hWij.trans (inf_le_left : t.X i ⊓ t.X j ≤ t.X i))
            (Scheme.Modules.trivializationGenerator M (t.iso i)) =
          (res hWij ↑(g i j) * res hWjk ↑(g j k)) •
            resM (hWjk.trans (inf_le_right : t.X j ⊓ t.X k ≤ t.X k))
              (Scheme.Modules.trivializationGenerator M (t.iso k)) := by
      rw [hgi, hsj, hgj, ← mul_smul]
    have hik :
        resM (hWij.trans (inf_le_left : t.X i ⊓ t.X j ≤ t.X i))
            (Scheme.Modules.trivializationGenerator M (t.iso i)) =
          res hWik ↑(g i k) •
            resM (hWjk.trans (inf_le_right : t.X j ⊓ t.X k ≤ t.X k))
              (Scheme.Modules.trivializationGenerator M (t.iso k)) := by
      rw [hsi, hgk, ← hsk]
    obtain ⟨_r, -, hr_unique⟩ :=
      Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator M (t.iso k)
        (homOfLE (hWjk.trans (inf_le_right : t.X j ⊓ t.X k ≤ t.X k)))
        (resM (hWij.trans (inf_le_left : t.X i ⊓ t.X j ≤ t.X i))
          (Scheme.Modules.trivializationGenerator M (t.iso i)))
    exact (hr_unique _ hprod).trans (hr_unique _ hik).symm
  have heval_ij :
      Point.evaluate (t.X i ⊓ t.X j) (g i j) z =
        Point.evaluate W (res hWij ↑(g i j)) z := by
    simpa [res] using Point.evaluate_res hWij ↑(g i j) z hzOpen
  have heval_jk :
      Point.evaluate (t.X j ⊓ t.X k) (g j k) z =
        Point.evaluate W (res hWjk ↑(g j k)) z := by
    simpa [res] using Point.evaluate_res hWjk ↑(g j k) z hzOpen
  have heval_ik :
      Point.evaluate (t.X i ⊓ t.X k) (g i k) z =
        Point.evaluate W (res hWik ↑(g i k)) z := by
    simpa [res] using Point.evaluate_res hWik ↑(g i k) z hzOpen
  have heval_mul :
      Point.evaluate W (res hWij ↑(g i j) * res hWjk ↑(g j k)) z =
        Point.evaluate W (res hWij ↑(g i j)) z *
          Point.evaluate W (res hWjk ↑(g j k)) z := by
    rw [← Point.evaluationHom_apply (z := ⟨z, hzW⟩),
      ← Point.evaluationHom_apply (z := ⟨z, hzW⟩),
      ← Point.evaluationHom_apply (z := ⟨z, hzW⟩)]
    exact RingHom.map_mul (Point.evaluationHom W ⟨z, hzW⟩).hom
      (res hWij ↑(g i j)) (res hWjk ↑(g j k))
  -- Evaluations land in K, so the restricted product may be commuted.
  rw [heval_jk, heval_ij, heval_ik, mul_comm, ← heval_mul, hmul]

end HodgeAtoms

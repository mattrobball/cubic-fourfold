module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_target
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- If `i : U ⟶ V` is equivariant along `p : G ⟶ H` between torsors and `X` carries compatible
`G`- and `H`-actions, then the morphism between algebraic associated bundles for `(U, X)` and
`(V, X)` induced by `i` lies over the base change `j : B ⟶ C` and the resulting square over `S`
is Cartesian. -/
theorem associatedBundle_map_isPullback {S : Scheme.{u}}
    {G H U V X B C : Over S}
    [GrpObj G] [GrpObj H] [ModObj G U] [ModObj H V]
    {actXG : G ⊗ X ⟶ X} {actXH : H ⊗ X ⟶ X}
    {πU : U ⟶ B} {πV : V ⟶ C}
    [HodgeAtoms.Stack.IsFppfGTorsor (G := G) πU]
    [HodgeAtoms.Stack.IsFppfGTorsor (G := H) πV]
    {p : G ⟶ H} {i : U ⟶ V} {j : B ⟶ C}
    (hproj : i ≫ πV = πU ≫ j)
    (hi : (p ⊗ₘ i) ≫ γ[H, V] = γ[G, U] ≫ i)
    (hX : (p ⊗ₘ 𝟙 X) ≫ actXH = actXG)
    {Y : Over B.left} {coverY : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (hY : IsAlgebraicAssociatedBundle γ[G, U] actXG πU Y coverY)
    {Z : Over C.left} {coverZ : V ⊗ X ⟶ (Over.map C.hom).obj Z}
    (hZ : IsAlgebraicAssociatedBundle γ[H, V] actXH πV Z coverZ) :
    ∃ f : (Over.map B.hom).obj Y ⟶ (Over.map C.hom).obj Z,
      f ≫ (Over.homMk Z.hom rfl : (Over.map C.hom).obj Z ⟶ C) =
        (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) ≫ j ∧
      coverY ≫ f = (i ▷ X) ≫ coverZ ∧
      IsPullback f (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)
        (Over.homMk Z.hom rfl : (Over.map C.hom).obj Z ⟶ C) j := by
  classical
  obtain ⟨hpbZ, hInvZ⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hZ
  let Z' : Over S := (Over.map C.hom).obj Z
  let gZ : Z' ⟶ C := Over.homMk Z.hom rfl
  let P : Over S := pullback gZ j
  let pZ : P ⟶ Z' := pullback.fst gZ j
  let pB : P ⟶ B := pullback.snd gZ j
  have hpZ : pZ ≫ gZ = pB ≫ j := pullback.condition
  let Y₂ : Over B.left := Over.mk pB.left
  let Y₂' : Over S := (Over.map B.hom).obj Y₂
  have hw_e : (Iso.refl P.left).hom ≫ Y₂'.hom = P.hom := by
    simpa only [Y₂', Y₂, Over.map_obj_hom, Over.mk_hom, Iso.refl_hom,
      Category.id_comp] using pB.w
  let e : P ≅ Y₂' := Over.isoMk (Iso.refl P.left) hw_e
  have he_hom_left : e.hom.left = 𝟙 P.left := by
    dsimp only [e]
    simpa only [Iso.refl_hom] using
      (Over.isoMk_hom_left (f := P) (g := Y₂') (hl := Iso.refl P.left) (hw := hw_e))
  have he_inv_left : e.inv.left = 𝟙 P.left := by
    dsimp only [e]
    simpa only [Iso.refl_inv] using
      (Over.isoMk_inv_left (f := P) (g := Y₂') (hl := Iso.refl P.left) (hw := hw_e))
  let gY₂ : Y₂' ⟶ B := Over.homMk Y₂.hom rfl
  let gY : (Over.map B.hom).obj Y ⟶ B := Over.homMk Y.hom rfl
  let q : Y₂' ⟶ Z' := e.inv ≫ pZ
  have he_pB : e.inv ≫ pB = gY₂ := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    simp only [gY₂, Y₂, Over.homMk_left, Over.mk_hom]
    rw [he_inv_left]
    exact Category.id_comp pB.left
  have he_gY₂ : e.hom ≫ gY₂ = pB := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    simp only [gY₂, Y₂, Over.homMk_left, Over.mk_hom]
    rw [he_hom_left]
    exact Category.id_comp pB.left
  have hcoverZ_gZ : coverZ ≫ gZ = fst V X ≫ πV := hpbZ.w
  have hcom : ((i ▷ X) ≫ coverZ) ≫ gZ = (fst U X ≫ πU) ≫ j := by
    calc
      ((i ▷ X) ≫ coverZ) ≫ gZ
          = (i ▷ X) ≫ (coverZ ≫ gZ) := Category.assoc _ _ _
      _ = (i ▷ X) ≫ (fst V X ≫ πV) := by rw [hcoverZ_gZ]
      _ = ((i ▷ X) ≫ fst V X) ≫ πV := (Category.assoc _ _ _).symm
      _ = (fst U X ≫ i) ≫ πV := by rw [whiskerRight_fst]
      _ = fst U X ≫ (i ≫ πV) := Category.assoc _ _ _
      _ = fst U X ≫ (πU ≫ j) := by rw [hproj]
      _ = (fst U X ≫ πU) ≫ j := (Category.assoc _ _ _).symm
  let coverP : U ⊗ X ⟶ P :=
    pullback.lift ((i ▷ X) ≫ coverZ) (fst U X ≫ πU) hcom
  have hcoverP_pZ : coverP ≫ pZ = (i ▷ X) ≫ coverZ := by
    dsimp [coverP, pZ]
    rw [pullback.lift_fst]
  have hcoverP_pB : coverP ≫ pB = fst U X ≫ πU := by
    dsimp [coverP, pB]
    rw [pullback.lift_snd]
  let cover₂ : U ⊗ X ⟶ Y₂' := coverP ≫ e.hom
  have hcover₂_q : cover₂ ≫ q = (i ▷ X) ≫ coverZ := by
    calc
      cover₂ ≫ q = (coverP ≫ (e.hom ≫ e.inv)) ≫ pZ := by
        simp only [cover₂, q, Category.assoc]
      _ = (coverP ≫ 𝟙 P) ≫ pZ := by rw [Iso.hom_inv_id]
      _ = coverP ≫ pZ := by rw [Category.comp_id]
      _ = (i ▷ X) ≫ coverZ := hcoverP_pZ
  have hcover₂_gY₂ : cover₂ ≫ gY₂ = fst U X ≫ πU := by
    calc
      cover₂ ≫ gY₂ = coverP ≫ (e.hom ≫ gY₂) := by
        simp only [cover₂, Category.assoc]
      _ = coverP ≫ pB := by rw [he_gY₂]
      _ = fst U X ≫ πU := hcoverP_pB
  have hq_gZ : q ≫ gZ = gY₂ ≫ j := by
    calc
      q ≫ gZ = e.inv ≫ (pZ ≫ gZ) := by
        simp only [q, Category.assoc]
      _ = e.inv ≫ (pB ≫ j) := by rw [hpZ]
      _ = (e.inv ≫ pB) ≫ j := (Category.assoc _ _ _).symm
      _ = gY₂ ≫ j := by rw [he_pB]
  have hProd : IsPullback (i ▷ X) (fst U X) (fst V X) i := by
    refine ⟨⟨whiskerRight_fst i X⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => lift s.snd (s.fst ≫ snd V X)) (fun s => ?_) (fun s => ?_)
      (fun s m h₁ h₂ => ?_)⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, s.condition]
      · rw [Category.assoc, whiskerRight_snd, lift_snd]
    · exact lift_fst _ _
    · apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, h₂]
      · rw [lift_snd, ← h₁, Category.assoc, whiskerRight_snd]
  have hpbRight : IsPullback q gY₂ gZ j := by
    have hbase : IsPullback pZ pB gZ j := IsPullback.of_hasPullback gZ j
    refine hbase.of_iso' e.symm (Iso.refl Z') (Iso.refl B) (Iso.refl C) ?_ ?_ ?_ ?_
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      rfl
    · simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using he_pB
    · simp
    · simp
  have hBigRaw : IsPullback ((i ▷ X) ≫ coverZ) (fst U X) gZ (i ≫ πV) :=
    IsPullback.paste_horiz hProd hpbZ
  have hBig : IsPullback (cover₂ ≫ q) (fst U X) gZ (πU ≫ j) := by
    rw [hcover₂_q, ← hproj]
    exact hBigRaw
  have hpbY₂ : IsPullback cover₂ (fst U X) gY₂ πU :=
    hBig.of_right hcover₂_gY₂ hpbRight
  have hactU : γ[G, U] ≫ πU = snd G U ≫ πU :=
    HodgeAtoms.Stack.IsFppfGTorsor.actOver (G := G) (π := πU)
  let L : G ⊗ (U ⊗ X) ⟶ U ⊗ X :=
    lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ actXG)
  let LH : H ⊗ (V ⊗ X) ⟶ V ⊗ X :=
    lift (H ◁ fst V X ≫ γ[H, V]) (H ◁ snd V X ≫ actXH)
  have hL_fst : L ≫ fst U X = G ◁ fst U X ≫ γ[G, U] := by
    simp only [L, lift_fst]
  have hL_snd : L ≫ snd U X = G ◁ snd U X ≫ actXG := by
    simp only [L, lift_snd]
  have hLH_fst : LH ≫ fst V X = H ◁ fst V X ≫ γ[H, V] := by
    simp only [LH, lift_fst]
  have hLH_snd : LH ≫ snd V X = H ◁ snd V X ≫ actXH := by
    simp only [LH, lift_snd]
  have hLH_inv : LH ≫ coverZ = snd H (V ⊗ X) ≫ coverZ := by
    simpa only [LH] using hInvZ
  have htensor : (G ◁ fst U X) ≫ (p ⊗ₘ i) =
      (p ⊗ₘ (i ▷ X)) ≫ (H ◁ fst V X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc]
  have htensor2 : (G ◁ snd U X) ≫ (p ⊗ₘ 𝟙 X) =
      (p ⊗ₘ (i ▷ X)) ≫ (H ◁ snd V X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc]
  have hL_iX : L ≫ (i ▷ X) = (p ⊗ₘ (i ▷ X)) ≫ LH := by
    apply CartesianMonoidalCategory.hom_ext
    · calc
        (L ≫ (i ▷ X)) ≫ fst V X
            = L ≫ ((i ▷ X) ≫ fst V X) := Category.assoc _ _ _
        _ = L ≫ (fst U X ≫ i) := by rw [whiskerRight_fst]
        _ = (L ≫ fst U X) ≫ i := (Category.assoc _ _ _).symm
        _ = (G ◁ fst U X ≫ γ[G, U]) ≫ i := by rw [hL_fst]
        _ = (G ◁ fst U X) ≫ (γ[G, U] ≫ i) := Category.assoc _ _ _
        _ = (G ◁ fst U X) ≫ ((p ⊗ₘ i) ≫ γ[H, V]) := by rw [← hi]
        _ = ((G ◁ fst U X) ≫ (p ⊗ₘ i)) ≫ γ[H, V] := (Category.assoc _ _ _).symm
        _ = ((p ⊗ₘ (i ▷ X)) ≫ (H ◁ fst V X)) ≫ γ[H, V] := by rw [htensor]
        _ = (p ⊗ₘ (i ▷ X)) ≫ ((H ◁ fst V X) ≫ γ[H, V]) := Category.assoc _ _ _
        _ = (p ⊗ₘ (i ▷ X)) ≫ (LH ≫ fst V X) := by rw [← hLH_fst]
        _ = ((p ⊗ₘ (i ▷ X)) ≫ LH) ≫ fst V X := (Category.assoc _ _ _).symm
    · calc
        (L ≫ (i ▷ X)) ≫ snd V X
            = L ≫ ((i ▷ X) ≫ snd V X) := Category.assoc _ _ _
        _ = L ≫ snd U X := by rw [whiskerRight_snd]
        _ = G ◁ snd U X ≫ actXG := hL_snd
        _ = (G ◁ snd U X) ≫ ((p ⊗ₘ 𝟙 X) ≫ actXH) := by rw [← hX]
        _ = ((G ◁ snd U X) ≫ (p ⊗ₘ 𝟙 X)) ≫ actXH := (Category.assoc _ _ _).symm
        _ = ((p ⊗ₘ (i ▷ X)) ≫ (H ◁ snd V X)) ≫ actXH := by rw [htensor2]
        _ = (p ⊗ₘ (i ▷ X)) ≫ ((H ◁ snd V X) ≫ actXH) := Category.assoc _ _ _
        _ = (p ⊗ₘ (i ▷ X)) ≫ (LH ≫ snd V X) := by rw [← hLH_snd]
        _ = ((p ⊗ₘ (i ▷ X)) ≫ LH) ≫ snd V X := (Category.assoc _ _ _).symm
  have hInvP_pZ :
      (L ≫ coverP) ≫ pZ = (snd G (U ⊗ X) ≫ coverP) ≫ pZ := by
    calc
      (L ≫ coverP) ≫ pZ
          = L ≫ (coverP ≫ pZ) := Category.assoc _ _ _
      _ = L ≫ ((i ▷ X) ≫ coverZ) := by rw [hcoverP_pZ]
      _ = (L ≫ (i ▷ X)) ≫ coverZ := (Category.assoc _ _ _).symm
      _ = ((p ⊗ₘ (i ▷ X)) ≫ LH) ≫ coverZ := by rw [hL_iX]
      _ = (p ⊗ₘ (i ▷ X)) ≫ (LH ≫ coverZ) := Category.assoc _ _ _
      _ = (p ⊗ₘ (i ▷ X)) ≫ (snd H (V ⊗ X) ≫ coverZ) := by rw [hLH_inv]
      _ = ((p ⊗ₘ (i ▷ X)) ≫ snd H (V ⊗ X)) ≫ coverZ := (Category.assoc _ _ _).symm
      _ = (snd G (U ⊗ X) ≫ (i ▷ X)) ≫ coverZ := by rw [tensorHom_snd]
      _ = snd G (U ⊗ X) ≫ ((i ▷ X) ≫ coverZ) := Category.assoc _ _ _
      _ = snd G (U ⊗ X) ≫ (coverP ≫ pZ) := by rw [hcoverP_pZ]
      _ = (snd G (U ⊗ X) ≫ coverP) ≫ pZ := (Category.assoc _ _ _).symm
  have hInvP_pB :
      (L ≫ coverP) ≫ pB = (snd G (U ⊗ X) ≫ coverP) ≫ pB := by
    calc
      (L ≫ coverP) ≫ pB
          = L ≫ (coverP ≫ pB) := Category.assoc _ _ _
      _ = L ≫ (fst U X ≫ πU) := by rw [hcoverP_pB]
      _ = (L ≫ fst U X) ≫ πU := (Category.assoc _ _ _).symm
      _ = (G ◁ fst U X ≫ γ[G, U]) ≫ πU := by rw [hL_fst]
      _ = (G ◁ fst U X) ≫ (γ[G, U] ≫ πU) := Category.assoc _ _ _
      _ = (G ◁ fst U X) ≫ (snd G U ≫ πU) := by rw [hactU]
      _ = ((G ◁ fst U X) ≫ snd G U) ≫ πU := (Category.assoc _ _ _).symm
      _ = (snd G (U ⊗ X) ≫ fst U X) ≫ πU := by rw [whiskerLeft_snd]
      _ = snd G (U ⊗ X) ≫ (fst U X ≫ πU) := Category.assoc _ _ _
      _ = snd G (U ⊗ X) ≫ (coverP ≫ pB) := by rw [hcoverP_pB]
      _ = (snd G (U ⊗ X) ≫ coverP) ≫ pB := (Category.assoc _ _ _).symm
  have hpbP : IsPullback pZ pB gZ j := IsPullback.of_hasPullback gZ j
  have hInvP : L ≫ coverP = snd G (U ⊗ X) ≫ coverP :=
    hpbP.hom_ext hInvP_pZ hInvP_pB
  have hInv₂ : L ≫ cover₂ = snd G (U ⊗ X) ≫ cover₂ := by
    calc
      L ≫ cover₂ = (L ≫ coverP) ≫ e.hom := by
        simp only [cover₂, Category.assoc]
      _ = (snd G (U ⊗ X) ≫ coverP) ≫ e.hom := by rw [hInvP]
      _ = snd G (U ⊗ X) ≫ cover₂ := by
        simp only [cover₂, Category.assoc]
  have hY₂ : IsAlgebraicAssociatedBundle γ[G, U] actXG πU Y₂ cover₂ :=
    (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mpr ⟨hpbY₂, hInv₂⟩
  obtain ⟨φ, hφ, -⟩ := isAlgebraicAssociatedBundle_existsUnique_iso hY hY₂
  let f : (Over.map B.hom).obj Y ⟶ (Over.map C.hom).obj Z :=
    (Over.map B.hom).map φ.hom ≫ q
  have hmapφ_gY₂ : (Over.map B.hom).map φ.hom ≫ gY₂ = gY := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    simp only [gY, gY₂, Over.homMk_left]
    rw [Over.map_map_left]
    exact φ.hom.w
  have hf_cover : coverY ≫ f = (i ▷ X) ≫ coverZ := by
    calc
      coverY ≫ f = (coverY ≫ (Over.map B.hom).map φ.hom) ≫ q := by
        simp only [f, Category.assoc]
      _ = cover₂ ≫ q := by rw [hφ]
      _ = (i ▷ X) ≫ coverZ := hcover₂_q
  have hf_base : f ≫ gZ = gY ≫ j := by
    calc
      f ≫ gZ = (Over.map B.hom).map φ.hom ≫ (q ≫ gZ) := by
        simp only [f, Category.assoc]
      _ = (Over.map B.hom).map φ.hom ≫ (gY₂ ≫ j) := by rw [hq_gZ]
      _ = ((Over.map B.hom).map φ.hom ≫ gY₂) ≫ j := (Category.assoc _ _ _).symm
      _ = gY ≫ j := by rw [hmapφ_gY₂]
  let eφ : (Over.map B.hom).obj Y ≅ (Over.map B.hom).obj Y₂ :=
    (Over.map B.hom).mapIso φ
  have hpbFinal : IsPullback f gY gZ j := by
    refine hpbRight.of_iso' eφ (Iso.refl Z') (Iso.refl B) (Iso.refl C) ?_ ?_ ?_ ?_
    · calc
        eφ.hom ≫ q = (Over.map B.hom).map φ.hom ≫ q := by
          rw [Functor.mapIso_hom]
        _ = f := rfl
        _ = f ≫ 𝟙 Z' := (Category.comp_id f).symm
    · simpa [eφ] using hmapφ_gY₂
    · simpa only [Iso.refl_hom, Category.comp_id] using Category.id_comp gZ
    · simpa only [Iso.refl_hom, Category.comp_id] using Category.id_comp j
  refine ⟨f, ?_, hf_cover, hpbFinal⟩
  simpa only [gY, gZ] using hf_base

end HodgeAtoms

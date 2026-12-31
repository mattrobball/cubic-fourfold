module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_unique
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- If `i : U ⟶ V` is equivariant along `p : G ⟶ H` between torsors and `X` carries compatible
`G`- and `H`-actions, then algebraic associated bundles for `(U, X)` and `(V, X)` are connected by
a morphism over the base change `j : B ⟶ C` commuting with the orbit covers. -/
theorem associatedBundle_map_of_equivariant {S : Scheme.{u}}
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
      coverY ≫ f = (i ▷ X) ≫ coverZ := by
  classical
  obtain ⟨hpbY, -⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY
  obtain ⟨hpbZ, hInvZ⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hZ
  let T : Over S := (Over.map C.hom).obj Z
  let Z' : Over B.left := Over.mk (fst B T).left
  let g : U ⊗ X ⟶ (Over.map B.hom).obj Z' :=
    lift (fst U X ≫ πU) ((i ▷ X) ≫ coverZ)
  have hg_fst : g ≫ fst B T = fst U X ≫ πU := by
    simp only [g, lift_fst]
  have hg_snd : g ≫ snd B T = (i ▷ X) ≫ coverZ := by
    simp only [g, lift_snd]
  have hgB : g ≫ (Over.homMk Z'.hom rfl : (Over.map B.hom).obj Z' ⟶ B) =
      fst U X ≫ πU := by
    change g ≫ fst B T = fst U X ≫ πU
    exact hg_fst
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
  have hgInv :
      lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ actXG) ≫ g =
        snd G (U ⊗ X) ≫ g := by
    change L ≫ g = snd G (U ⊗ X) ≫ g
    apply CartesianMonoidalCategory.hom_ext
    · calc
        (L ≫ g) ≫ fst B T
            = L ≫ (g ≫ fst B T) := Category.assoc _ _ _
        _ = L ≫ (fst U X ≫ πU) := by rw [hg_fst]
        _ = (L ≫ fst U X) ≫ πU := (Category.assoc _ _ _).symm
        _ = (G ◁ fst U X ≫ γ[G, U]) ≫ πU := by rw [hL_fst]
        _ = (G ◁ fst U X) ≫ (γ[G, U] ≫ πU) := Category.assoc _ _ _
        _ = (G ◁ fst U X) ≫ (snd G U ≫ πU) := by rw [hactU]
        _ = ((G ◁ fst U X) ≫ snd G U) ≫ πU := (Category.assoc _ _ _).symm
        _ = (snd G (U ⊗ X) ≫ fst U X) ≫ πU := by rw [whiskerLeft_snd]
        _ = snd G (U ⊗ X) ≫ (fst U X ≫ πU) := Category.assoc _ _ _
        _ = snd G (U ⊗ X) ≫ (g ≫ fst B T) := by rw [hg_fst]
        _ = (snd G (U ⊗ X) ≫ g) ≫ fst B T := (Category.assoc _ _ _).symm
    · calc
        (L ≫ g) ≫ snd B T
            = L ≫ (g ≫ snd B T) := Category.assoc _ _ _
        _ = L ≫ ((i ▷ X) ≫ coverZ) := by rw [hg_snd]
        _ = (L ≫ (i ▷ X)) ≫ coverZ := (Category.assoc _ _ _).symm
        _ = ((p ⊗ₘ (i ▷ X)) ≫ LH) ≫ coverZ := by rw [hL_iX]
        _ = (p ⊗ₘ (i ▷ X)) ≫ (LH ≫ coverZ) := Category.assoc _ _ _
        _ = (p ⊗ₘ (i ▷ X)) ≫ (snd H (V ⊗ X) ≫ coverZ) := by rw [hLH_inv]
        _ = ((p ⊗ₘ (i ▷ X)) ≫ snd H (V ⊗ X)) ≫ coverZ := (Category.assoc _ _ _).symm
        _ = (snd G (U ⊗ X) ≫ (i ▷ X)) ≫ coverZ := by rw [tensorHom_snd]
        _ = snd G (U ⊗ X) ≫ ((i ▷ X) ≫ coverZ) := Category.assoc _ _ _
        _ = snd G (U ⊗ X) ≫ (g ≫ snd B T) := by rw [hg_snd]
        _ = (snd G (U ⊗ X) ≫ g) ≫ snd B T := (Category.assoc _ _ _).symm
  obtain ⟨φ, hφ, hφ_uniq⟩ :=
    isAlgebraicAssociatedBundle_existsUnique_hom hY g hgB hgInv
  let f : (Over.map B.hom).obj Y ⟶ (Over.map C.hom).obj Z :=
    (Over.map B.hom).map φ ≫ snd B T
  have hf_cover : coverY ≫ f = (i ▷ X) ≫ coverZ := by
    calc
      coverY ≫ f = (coverY ≫ (Over.map B.hom).map φ) ≫ snd B T :=
        (Category.assoc _ _ _).symm
      _ = g ≫ snd B T := by rw [hφ]
      _ = (i ▷ X) ≫ coverZ := hg_snd
  have hcomp :
      coverY ≫ (f ≫ (Over.homMk Z.hom rfl : (Over.map C.hom).obj Z ⟶ C)) =
        coverY ≫ ((Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) ≫ j) := by
    calc
      coverY ≫ (f ≫ (Over.homMk Z.hom rfl : (Over.map C.hom).obj Z ⟶ C))
          = (coverY ≫ f) ≫ (Over.homMk Z.hom rfl : (Over.map C.hom).obj Z ⟶ C) :=
              (Category.assoc _ _ _).symm
      _ = ((i ▷ X) ≫ coverZ) ≫ (Over.homMk Z.hom rfl : (Over.map C.hom).obj Z ⟶ C) := by
            rw [hf_cover]
      _ = (i ▷ X) ≫ (coverZ ≫ (Over.homMk Z.hom rfl : (Over.map C.hom).obj Z ⟶ C)) :=
            Category.assoc _ _ _
      _ = (i ▷ X) ≫ (fst V X ≫ πV) := by rw [hpbZ.w]
      _ = ((i ▷ X) ≫ fst V X) ≫ πV := (Category.assoc _ _ _).symm
      _ = (fst U X ≫ i) ≫ πV := by rw [whiskerRight_fst]
      _ = fst U X ≫ (i ≫ πV) := Category.assoc _ _ _
      _ = fst U X ≫ (πU ≫ j) := by rw [hproj]
      _ = (fst U X ≫ πU) ≫ j := (Category.assoc _ _ _).symm
      _ = (coverY ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)) ≫ j := by
            rw [hpbY.w]
      _ = coverY ≫ ((Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) ≫ j) :=
            Category.assoc _ _ _
  have hpbYScheme : IsPullback coverY.left (fst U X).left Y.hom πU.left :=
    hpbY.map (Over.forget S)
  have hFlatπU : Flat πU.left :=
    HodgeAtoms.Stack.IsFppfGTorsor.isFlat (G := G) (π := πU)
  have hSurjπU : Surjective πU.left :=
    HodgeAtoms.Stack.IsFppfGTorsor.isSurjective (G := G) (π := πU)
  have hLfpπU : LocallyOfFinitePresentation πU.left :=
    HodgeAtoms.Stack.IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := πU)
  have hFlatCover : Flat coverY.left :=
    MorphismProperty.of_isPullback (P := @Flat) hpbYScheme.flip hFlatπU
  have hSurjCover : Surjective coverY.left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpbYScheme.flip hSurjπU
  have hLfpCover : LocallyOfFinitePresentation coverY.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpbYScheme.flip hLfpπU
  have hSheafC :
      Presieve.IsSheafFor (yoneda.obj C.left) (Presieve.singleton coverY.left) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
      (yoneda.obj C.left)).isSheafFor_of_mem_precoverage
      (Scheme.Hom.singleton_mem_fppfPrecoverage coverY.left)
  have hcancel : ∀ a b : Y.left ⟶ C.left,
      coverY.left ≫ a = coverY.left ≫ b → a = b := by
    intro a b hab
    obtain ⟨y, hy, hyuniq⟩ :=
      (Presieve.isSheafFor_singleton.mp hSheafC) (coverY.left ≫ a)
        (fun p₁ p₂ hp => by
          change p₁ ≫ (coverY.left ≫ a) = p₂ ≫ (coverY.left ≫ a)
          rw [← Category.assoc, ← Category.assoc, hp])
    exact (hyuniq a rfl).trans (hyuniq b hab.symm).symm
  have hbase :
      f ≫ (Over.homMk Z.hom rfl : (Over.map C.hom).obj Z ⟶ C) =
        (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) ≫ j := by
    apply Over.OverMorphism.ext
    apply hcancel
    have hleft := congrArg CommaMorphism.left hcomp
    simpa only [Over.comp_left] using hleft
  exact ⟨f, hbase, hf_cover⟩

end HodgeAtoms

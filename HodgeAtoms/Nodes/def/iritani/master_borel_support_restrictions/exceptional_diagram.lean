module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "P[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (I).blowUpπ ≫ (X).hom)

/-- The exceptional projection commutes with the blowdown and the centre inclusion. -/
theorem masterExceptionalProj_comp_inclusion {S : Scheme} (X : Over S)
    (I : X.left.IdealSheafData) :
    masterExceptionalProj X I ≫ (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) =
      (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) ≫
        (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) := by
  apply Over.OverMorphism.ext
  change (masterExceptionalProj X I).left ≫ I.subschemeι =
    I.exceptionalDivisor.subschemeι ≫ I.blowUpπ
  rw [masterExceptionalProj_left, Scheme.IdealSheafData.comapIso_hom_snd]
  exact Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- The two fixed loci on the deformation exceptional divisor lie above the centre
by the identity and by the ordinary exceptional projection, respectively. -/
theorem masterExceptionalDiagram {S : Scheme} (X : Over S) (I : X.left.IdealSheafData)
    {model : Σ T : Grp (Over S), ModObj T.X P[S]} (g : degenerationGeometry X I model) :
    let C := masterBlowupCentre X I
    let E := D[X ⊗ P[S], C]
    let i := masterBlowupExceptionalι X I
    let k : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let b : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    ∃ (e : Z[X ⊗ P[S], C] ≅ Z[X,I]) (s : Z[X,I] ⟶ E) (j : D[X,I] ⟶ E),
      let f := masterExceptionalProj (X ⊗ P[S]) C ≫ e.hom
      f ≫ b = i ≫ masterBlowupBlowdown X I ≫ fst X P[S] ∧
      s ≫ i = g.centerComponent ∧ j ≫ i = k ≫ g.special ∧
      s ≫ f = 𝟙 _ ∧ j ≫ f = masterExceptionalProj X I := by
  intro C E i k b
  let M := X ⊗ P[S]
  let a : Z[M,C] ⟶ M := Over.homMk C.subschemeι rfl
  let l := CartesianMonoidalCategory.lift (𝟙 X)
    (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
  have hel : g.centerIso.hom ≫ I.subschemeι ≫ l.left = C.subschemeι := g.centerIso_over
  have he : g.centerIso.hom ≫ (I.subschemeι ≫ X.hom) = C.subschemeι ≫ M.hom := by
    rw [← hel, Category.assoc, Category.assoc, Over.w l]
  let e : Z[M,C] ≅ Z[X,I] := Over.isoMk g.centerIso he
  have hea : e.hom ≫ b ≫ l = a := Over.OverMorphism.ext hel
  let f := masterExceptionalProj M C ≫ e.hom
  let π := masterBlowupBlowdown X I
  have hπ : i ≫ π =
      (Over.homMk C.exceptionalDivisor.subschemeι rfl : E ⟶ Bl[M,C]) ≫
        (Over.homMk C.blowUpπ rfl : Bl[M,C] ⟶ M) := by
    apply Over.OverMorphism.ext
    change (masterBlowupExceptionalι X I).left ≫ (masterBlowupBlowdown X I).left =
      C.exceptionalDivisor.subschemeι ≫ C.blowUpπ
    rw [masterBlowupExceptionalι_left, masterBlowupBlowdown_left, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] <;> rfl
  have hfb : f ≫ b = i ≫ π ≫ fst X P[S] := by
    rw [← Category.assoc i, hπ, ← masterExceptionalProj_comp_inclusion M C]
    change f ≫ b = (masterExceptionalProj M C ≫ a) ≫ fst X P[S]
    rw [← hea]
    simp only [f, l, Category.assoc, lift_fst, Category.comp_id]
  have liftToE (A : Over S) (u : A ⟶ masterBlowup X I)
      (v : A.left ⟶ C.exceptionalDivisor.subscheme)
      (hv : v ≫ C.exceptionalDivisor.subschemeι = u.left ≫ eqToHom (masterBlowup_left X I)) :
      ∃ w : A ⟶ E, w ≫ i = u := by
    have hvi : v ≫ i.left = u.left := by
      dsimp only [i]
      rw [masterBlowupExceptionalι_left, ← Category.assoc, hv, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hw : v ≫ E.hom = A.hom := by
      rw [← Over.w i, ← Category.assoc, hvi, Over.w]
    exact ⟨Over.homMk v hw, Over.OverMorphism.ext hvi⟩
  obtain ⟨s, hs⟩ := liftToE _ g.centerComponent g.zeroSection g.center_eq.symm
  let v := g.special.left ≫ eqToHom (masterBlowup_left X I)
  have hv : C.exceptionalDivisor ≤ I.exceptionalDivisor.map v := by
    rw [← g.special_exceptional]
    exact C.exceptionalDivisor.le_map_comap v
  obtain ⟨j, hj⟩ := liftToE _ (k ≫ g.special)
    (I.exceptionalDivisor.subschemeMap C.exceptionalDivisor v hv) (by
      rw [Scheme.IdealSheafData.subschemeMap_subschemeι]
      exact (Category.assoc _ _ _).symm)
  have hc : g.centerComponent ≫ π = b ≫ l := Over.OverMorphism.ext g.center_over
  haveI : Mono b.left := inferInstanceAs (Mono I.subschemeι)
  haveI : Mono b := Over.mono_of_mono_left b
  refine ⟨e, s, j, hfb, hs, hj, ?_, ?_⟩
  · apply (cancel_mono b).mp
    change (s ≫ f) ≫ b = _
    rw [Category.assoc, hfb, ← Category.assoc, hs, ← Category.assoc, hc,
      Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  · apply (cancel_mono b).mp
    change (j ≫ f) ≫ b = masterExceptionalProj X I ≫
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X)
    refine (Category.assoc j f b).trans ((congrArg (j ≫ ·) hfb).trans
      (((reassoc_of% hj) _).trans ?_))
    dsimp only [π]
    rw [← Category.assoc g.special (masterBlowupBlowdown X I) _,
      g.special_over, Category.assoc, lift_fst, Category.comp_id]
    exact (masterExceptionalProj_comp_inclusion X I).symm

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Invertible
import HodgeAtoms.Nodes.«def».chow.torus_character_line.descent
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A square of isomorphisms read with inverses gives the square read with the maps. -/
private theorem iso_square_of_inv {C : Type*} [Category C] {A A' B B' : C} (a : A ≅ A')
    (b : B ≅ B') (φ : A ⟶ B) (ψ : A' ⟶ B') (h : a.inv ≫ φ = ψ ≫ b.inv) :
    φ ≫ b.hom = a.hom ≫ ψ := by
  rw [(Iso.inv_comp_eq a).1 h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Moving a morphism past a commuting square. -/
private theorem comp_square {C : Type*} [Category C] {A B D : C} (a : A ⟶ B) (m : B ⟶ B)
    (f : B ⟶ D) (t : D ⟶ D) (h : m ≫ f = f ≫ t) : (a ≫ m) ≫ f = (a ≫ f) ≫ t := by
  rw [Category.assoc, h, Category.assoc]

/-- The free module of rank one is the structure sheaf. -/
def lineFrame (Y : Scheme.{u}) :
    (FiniteLocallyFreeSheaf.free Y (ULift.{u} (Fin 1))).obj ≅ 𝟙_ Y.Modules :=
  Stacks.SheafOfModules.Invertible.freeUniqueIso (ULift.{u} (Fin 1))

private theorem lineFrame_pullback {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin 1))).hom ≫
        (lineFrame Y).hom =
      (Scheme.Modules.pullback f).map (lineFrame X).hom ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom := by
  have hinv : ∀ Z : Scheme.{u},
      (lineFrame Z).inv = SheafOfModules.ιFree (default : ULift.{u} (Fin 1)) := fun Z => by
    rw [lineFrame, Stacks.SheafOfModules.Invertible.freeUniqueIso, SheafOfModules.ιFree]
    exact CategoryTheory.Limits.coproductUniqueIso_inv _
  have h : (Scheme.Modules.pullback f).map (lineFrame X).inv ≫
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin 1))).hom =
      (Scheme.Modules.pullbackObjUnitIso f).hom ≫ (lineFrame Y).inv := by
    rw [hinv X, hinv Y, Scheme.Modules.pullbackObjUnitIso_hom]
    exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom
      f.toRingCatSheafHom (default : ULift.{u} (Fin 1))
  exact iso_square_of_inv ((Scheme.Modules.pullback f).mapIso (lineFrame X)) (lineFrame Y) _ _ h

private theorem freeMatrixHom_unitMat_lineFrame {Y : Scheme.{u}} (a : Γ(Y, ⊤)) :
    (FiniteLocallyFreeSheaf.freeMatrixHom (unitMat a)).hom ≫ (lineFrame Y).hom =
      (lineFrame Y).hom ≫ Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) a := by
  have hinv : (lineFrame Y).inv = SheafOfModules.ιFree (default : ULift.{u} (Fin 1)) := by
    rw [lineFrame, Stacks.SheafOfModules.Invertible.freeUniqueIso, SheafOfModules.ιFree]
    exact CategoryTheory.Limits.coproductUniqueIso_inv _
  have h : (lineFrame Y).inv ≫ (FiniteLocallyFreeSheaf.freeMatrixHom (unitMat a)).hom =
      Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) a ≫ (lineFrame Y).inv := by
    rw [hinv]
    refine (FiniteLocallyFreeSheaf.ιFree_freeMatrixHom (unitMat a)
      (default : ULift.{u} (Fin 1))).trans ?_
    rw [FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply, Fintype.sum_unique, unitMat_apply]
    rfl
  exact iso_square_of_inv (lineFrame Y) (lineFrame Y) _ _ h

/-- The trivialisation at a point `f` of the cover induced by a trivialisation `triv` of the
pullback of `L` to the cover. -/
def lineTrivAt {X P Y : Scheme.{u}} {π : P ⟶ X} {L : X.Modules}
    (triv : (Scheme.Modules.pullback π).obj L ≅ 𝟙_ P.Modules) (f : Y ⟶ P) {q : Y ⟶ X}
    (hf : f ≫ π = q) : (Scheme.Modules.pullback q).obj L ≅ 𝟙_ Y.Modules :=
  (Scheme.Modules.pullbackCongr hf).symm.app L ≪≫
    (Scheme.Modules.pullbackComp f π).symm.app L ≪≫
    (Scheme.Modules.pullback f).mapIso triv ≪≫ Scheme.Modules.pullbackObjUnitIso f

/-- The trivialisation at a point of the cover is the pulled-back trivialisation, read through
the comparison isomorphisms. -/
theorem lineTrivAt_hom {X P Y : Scheme.{u}} {π : P ⟶ X} {L : X.Modules}
    (triv : (Scheme.Modules.pullback π).obj L ≅ 𝟙_ P.Modules) (f : Y ⟶ P) {q : Y ⟶ X}
    (hf : f ≫ π = q) :
    (lineTrivAt triv f hf).hom = (Scheme.Modules.pullbackCongr hf).inv.app L ≫
      (Scheme.Modules.pullbackComp f π).inv.app L ≫
      (Scheme.Modules.pullback f).map triv.hom ≫ (Scheme.Modules.pullbackObjUnitIso f).hom := by
  rfl

/-- The function on the cover attached to a section of `L` by a trivialisation. -/
def lineCoord {X P : Scheme.{u}} {π : P ⟶ X} {L : X.Modules}
    (triv : (Scheme.Modules.pullback π).obj L ≅ 𝟙_ P.Modules) (U : X.Opens) (V : P.Opens)
    (hV : V ≤ π ⁻¹ᵁ U) (s : Γ(L, U)) : Γ(P, V) :=
  triv.hom.app V (π.pullbackSectionsLE L U V hV s)

/-- The function attached to a section is the trivialisation applied to its pullback. -/
theorem lineCoord_def {X P : Scheme.{u}} {π : P ⟶ X} {L : X.Modules}
    (triv : (Scheme.Modules.pullback π).obj L ≅ 𝟙_ P.Modules) (U : X.Opens) (V : P.Opens)
    (hV : V ≤ π ⁻¹ᵁ U) (s : Γ(L, U)) :
    lineCoord triv U V hV s = triv.hom.app V (π.pullbackSectionsLE L U V hV s) := by
  rfl

/-- The trivialisation at a point of the cover reads a pulled-back section by restricting its
function along the point. -/
theorem lineTrivAt_apply {X P Y : Scheme.{u}} {π : P ⟶ X} {L : X.Modules}
    (triv : (Scheme.Modules.pullback π).obj L ≅ 𝟙_ P.Modules) (f : Y ⟶ P) {q : Y ⟶ X}
    (hf : f ≫ π = q) (U : X.Opens) (W : Y.Opens) (hW : W ≤ q ⁻¹ᵁ U)
    (s : Γ(L, U)) :
    (lineTrivAt triv f hf).hom.app W (q.pullbackSectionsLE L U W hW s) =
      f.appLE (π ⁻¹ᵁ U) W (by subst hf; exact hW)
        (lineCoord triv U (π ⁻¹ᵁ U) le_rfl s) := by
  subst hf
  have h1 : ((Scheme.Modules.pullbackCongr (rfl : f ≫ π = f ≫ π)).symm.app L).hom.app W
      ((f ≫ π).pullbackSectionsLE L U W hW s) = (f ≫ π).pullbackSectionsLE L U W hW s := by
    have h0 : (Scheme.Modules.pullbackCongr (rfl : f ≫ π = f ≫ π)).symm.app L = Iso.refl _ := by
      apply Iso.ext
      simp [Scheme.Modules.pullbackCongr]
    rw [h0]
    rfl
  have h2 := Scheme.Hom.pullbackSectionsLE_comp π L U f (π ⁻¹ᵁ U) le_rfl (W := W) hW s
  have h3 := Scheme.Hom.pullbackSectionsLE_naturality f ((Scheme.Modules.pullback π).obj L)
    (π ⁻¹ᵁ U) W hW triv.hom (π.pullbackSectionsLE L U (π ⁻¹ᵁ U) le_rfl s)
  have h4 := pullbackObjUnitIso_pullbackSectionsLE f (π ⁻¹ᵁ U) W hW
    (lineCoord triv U (π ⁻¹ᵁ U) le_rfl s)
  change (Scheme.Modules.pullbackObjUnitIso f).hom.app W
    (((Scheme.Modules.pullback f).map triv.hom).app W
      (((Scheme.Modules.pullbackComp f π).inv.app L).app W
        (((Scheme.Modules.pullbackCongr (rfl : f ≫ π = f ≫ π)).symm.app L).hom.app W
          ((f ≫ π).pullbackSectionsLE L U W hW s)))) = _
  rw [h1, h2, h3]
  exact h4

/-- A line bundle on `X` trivialised on a cover `P` of `X`, whose two trivialisations over any
pair of points of `P` with the same image differ by the unit `c`. -/
structure CocycleLine {X P : Scheme.{u}} (π : P ⟶ X)
    (c : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P), f₁ ≫ π = f₂ ≫ π → Γ(Y, ⊤)ˣ) where
  /-- The line bundle. -/
  line : FiniteLocallyFreeSheaf X
  /-- It has rank one. -/
  rank : ∀ x : X, line.rank x = 1
  /-- Its trivialisation on the cover. -/
  triv : (Scheme.Modules.pullback π).obj line.obj ≅ 𝟙_ P.Modules
  /-- The two trivialisations over a pair of points differ by the cocycle. -/
  compat : ∀ {Y : Scheme.{u}} {q : Y ⟶ X} (f₁ f₂ : Y ⟶ P) (hf₁ : f₁ ≫ π = q)
    (hf₂ : f₂ ≫ π = q),
    (lineTrivAt triv f₂ hf₂).hom = (lineTrivAt triv f₁ hf₁).hom ≫
      Scheme.Modules.globalSectionsSmul (𝟙_ Y.Modules) (c f₁ f₂ (hf₁.trans hf₂.symm)).val

/-- Functoriality moves a pulled-back map past a commuting square. -/
private theorem map_comp_square {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {M N K : C} (t : M ⟶ N) (g : N ⟶ K) {A B E G : D} (a : A ⟶ B) (b : B ⟶ F.obj M)
    (d : F.obj N ⟶ E) (e : E ⟶ G) (h : F.obj K ⟶ G) (sq : d ≫ e = F.map g ≫ h) :
    a ≫ b ≫ F.map (t ≫ g) ≫ h = (a ≫ b ≫ F.map t ≫ d) ≫ e := by
  simp only [Functor.map_comp, Category.assoc, sq]

/-- The trivialisation at a point of the cover, with values in the free module. -/
private def freeTrivAt {X P Y : Scheme.{u}} {π : P ⟶ X} {L : X.Modules}
    (triv : (Scheme.Modules.pullback π).obj L ≅
      (FiniteLocallyFreeSheaf.free P (ULift.{u} (Fin 1))).obj)
    (f : Y ⟶ P) {q : Y ⟶ X} (hf : f ≫ π = q) :
    (Scheme.Modules.pullback q).obj L ⟶
      (FiniteLocallyFreeSheaf.free Y (ULift.{u} (Fin 1))).obj :=
  (Scheme.Modules.pullbackCongr hf).inv.app L ≫
    (Scheme.Modules.pullbackComp f π).inv.app L ≫
    (Scheme.Modules.pullback f).map triv.hom ≫
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin 1))).hom

/-- A unit cocycle on an fpqc cover has a line bundle. -/
theorem nonempty_cocycleLine {X P : Scheme.{u}} (π : P ⟶ X)
    [IsAffineHom π] [Flat π] [Surjective π]
    (c : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P), f₁ ≫ π = f₂ ≫ π → Γ(Y, ⊤)ˣ)
    (hcoc : ∀ {Y : Scheme.{u}} (f₁ f₂ f₃ : Y ⟶ P) (h₁₂ : f₁ ≫ π = f₂ ≫ π)
      (h₂₃ : f₂ ≫ π = f₃ ≫ π),
      c f₁ f₂ h₁₂ * c f₂ f₃ h₂₃ = c f₁ f₃ (h₁₂.trans h₂₃))
    (cpull : ∀ {Y' Y : Scheme.{u}} (u : Y' ⟶ Y) (f₁ f₂ : Y ⟶ P) (h : f₁ ≫ π = f₂ ≫ π),
      (c (u ≫ f₁) (u ≫ f₂) (by rw [Category.assoc, Category.assoc, h])).val =
        u.appTop.hom (c f₁ f₂ h).val) :
    Nonempty (CocycleLine π c) := by
  obtain ⟨L, triv, hrank, hcompat⟩ := rankOneDescent_exists π c hcoc cpull
  refine ⟨⟨L, hrank, triv ≪≫ lineFrame P, fun {Y q} f₁ f₂ hf₁ hf₂ => ?_⟩⟩
  have key : ∀ (f : Y ⟶ P) (hf : f ≫ π = q),
      (lineTrivAt (triv ≪≫ lineFrame P) f hf).hom =
        freeTrivAt triv f hf ≫ (lineFrame Y).hom := fun f hf =>
    map_comp_square (Scheme.Modules.pullback f) triv.hom (lineFrame P).hom _ _ _ _ _
      (lineFrame_pullback f)
  have hc : freeTrivAt triv f₁ hf₁ ≫
      (FiniteLocallyFreeSheaf.freeMatrixHom (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom =
      freeTrivAt triv f₂ hf₂ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans (hcompat f₁ f₂ hf₁ hf₂))
  rw [key f₁ hf₁, key f₂ hf₂, ← hc]
  exact comp_square _ _ _ _ (freeMatrixHom_unitMat_lineFrame _)

end HodgeAtoms.Stack

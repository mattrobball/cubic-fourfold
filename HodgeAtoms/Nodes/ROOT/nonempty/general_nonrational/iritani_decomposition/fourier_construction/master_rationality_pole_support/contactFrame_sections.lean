module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_unit_section

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms
universe u
variable {S : Scheme.{u}} (G : Grp (Over S))
local notation "E" => torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X

set_option backward.isDefEq.respectTransparency false

theorem contactFrame_aligned {x y x' y' : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck} (i : x' ≅ x) (j : y' ≅ y)
    (a : x ⟶ y) (a' : x' ⟶ y') (ha : a' ≫ j.hom = i.hom ≫ a)
    (r : y.base ⟶ ((torsorTotalSpace G).obj y).X)
    (r' : y'.base ⟶ ((torsorTotalSpace G).obj y').X)
    (hr : r' ≫ (E).map j.hom = j.hom.base ≫ r)
    (l : x.base ⟶ ((torsorTotalSpace G).obj x).X)
    (hl : l ≫ x.fiber.π = 𝟙 _) (h : l ≫ (E).map a = a.base ≫ r) :
    ∃ l' : x'.base ⟶ ((torsorTotalSpace G).obj x').X,
      l' ≫ x'.fiber.π = 𝟙 _ ∧ l' ≫ (E).map i.hom = i.hom.base ≫ l ∧
        l' ≫ (E).map a' = a'.base ≫ r' := by
  obtain ⟨l', hl', he⟩ := contact_aligned_section G i.hom l hl
  change l' ≫ (E).map i.hom = _ at he
  refine ⟨l', hl', he, ?_⟩
  have hb : a'.base ≫ j.hom.base = i.hom.base ≫ a.base := congrArg (fun k => k.base) ha
  rw [← cancel_mono ((E).map j.hom), Category.assoc, ← Functor.map_comp, ha,
    Functor.map_comp, ← Category.assoc, he, Category.assoc, h, Category.assoc, hr,
    ← Category.assoc, ← hb, Category.assoc]

theorem contactFrame_sections {x y x' y' : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck} (i : x' ≅ x) (j : y' ≅ y)
    (a b : x ⟶ y) (a' b' : x' ⟶ y') (ha : a' ≫ j.hom = i.hom ≫ a)
    (hb : b' ≫ j.hom = i.hom ≫ b)
    (r : y.base ⟶ ((torsorTotalSpace G).obj y).X)
    (r' : y'.base ⟶ ((torsorTotalSpace G).obj y').X)
    (hr : r' ≫ (E).map j.hom = j.hom.base ≫ r)
    (l m : x.base ⟶ ((torsorTotalSpace G).obj x).X)
    (g : x.base ⟶ G.X)
    (hl : l ≫ x.fiber.π = 𝟙 _) (hm : m ≫ x.fiber.π = 𝟙 _)
    (h : l ≫ (E).map a = a.base ≫ r) (k : m ≫ (E).map b = b.base ≫ r)
    (hg : g • m = l) :
    ∃ l' m' : x'.base ⟶ ((torsorTotalSpace G).obj x').X,
      l' ≫ x'.fiber.π = 𝟙 _ ∧ m' ≫ x'.fiber.π = 𝟙 _ ∧
      l' ≫ (E).map a' = a'.base ≫ r' ∧ m' ≫ (E).map b' = b'.base ≫ r' ∧
      (i.hom.base ≫ g) • m' = l' := by
  obtain ⟨l', hl', ll, hlr⟩ := contactFrame_aligned G i j a a' ha r r' hr l hl h
  obtain ⟨m', hm', mm, hmr⟩ := contactFrame_aligned G i j b b' hb r r' hr m hm k
  refine ⟨l', m', hl', hm', hlr, hmr, ?_⟩
  let k := (torsorTotalSpace G).map i.hom
  have : IsModHom G.X k.hom := k.isModHom
  have hmono : Mono k.hom := inferInstanceAs (Mono ((E).map i.hom))
  change m' ≫ k.hom = _ at mm
  change l' ≫ k.hom = _ at ll
  rw [← cancel_mono k.hom, IsModHom.map_smul (M := G.X) k.hom, mm, ← ModObj.comp_smul, hg, ll]

open MonoidalCategory CartesianMonoidalCategory in
theorem contactFrame_gauge {X U U' : Over S} {V W : Scheme.{u}}
    (χ : W ⟶ U.left) (χ' : W ⟶ U'.left) (k : U' ⟶ U) (hk : χ' ≫ k.left = χ)
    (g : U ⟶ G.X) (m : U' ⟶ X) (π : V ⟶ W) (t : W ⟶ V)
    (u : V ⟶ (G.X ⊗ X).left) (ht : t ≫ π = 𝟙 _)
    (hg : u ≫ (fst G.X X).left = π ≫ χ ≫ g.left)
    (hm : t ≫ u ≫ (snd G.X X).left = χ' ≫ m.left) :
    t ≫ u = χ' ≫ (lift (k ≫ g) m).left := by
  apply Over.tensorObj_ext
  · rw [Category.assoc, ← Over.fst_left, hg, ← Category.assoc, ht, Category.id_comp,
      Category.assoc, Over.lift_left, Over.fst_left, Limits.pullback.lift_fst, Over.comp_left,
      ← Category.assoc χ', hk]
  · rw [Category.assoc, ← Over.snd_left, hm, Category.assoc, Over.lift_left, Over.snd_left,
      Limits.pullback.lift_snd]

end HodgeAtoms

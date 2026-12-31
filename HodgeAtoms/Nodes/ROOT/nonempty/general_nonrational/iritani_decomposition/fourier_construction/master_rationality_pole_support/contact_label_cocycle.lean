module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_gauge_cocycle

public section

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Stacks.Groupoids
open scoped MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The two endpoint equations for an action arrow in the test coordinates. -/
theorem contact_label_endpoints {S : Scheme} {G X U V : Over S} [GrpObj G] [ModObj G X]
    {D E : Scheme} (k : D ⟶ E) (i : D ⟶ U.left) (j : E ⟶ V.left) (d : U ⟶ V)
    (h : k ≫ j = i ≫ d.left) (x : U ⟶ X) (y : V ⟶ X) (g : U ⟶ G)
    (hg : g • x = d ≫ y) :
    let u := i ≫ (lift g x).left
    u ≫ (ModObj.smul (M := G) (X := X)).left = k ≫ j ≫ y.left ∧
      u ≫ (snd G X).left = i ≫ x.left := by
  intro u
  dsimp only [u]
  constructor
  · rw [Category.assoc, ← Over.comp_left, ← Hom.smul_def, hg,
      ← Category.assoc k, h, Category.assoc, Over.comp_left]
  · rw [Category.assoc, ← Over.comp_left, lift_snd]

/-- On a pair of marked test arrows, reindex the second action arrow
to the first test before applying the cocycle. -/
theorem contact_label_cocycle {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} {p : X ⟶ S} [ModObj G (Over.mk p)] {M : X.Modules}
    (lin : CoherentLinearizationGeneral (G := G) p M)
    {U V : Over S} {D E : Scheme} (k : D ⟶ E)
    (i : D ⟶ U.left) (j : E ⟶ V.left) (d : U ⟶ V) (hn : k ≫ j = i ≫ d.left)
    (x : U ⟶ Over.mk p) (y : V ⟶ Over.mk p) (g : U ⟶ G) (h : V ⟶ G) (l : U ⟶ G)
    (hg : g • x = d ≫ y) (hl : l = (d ≫ h) * g) :
    let a := (ModObj.smul (M := G) (X := Over.mk p)).left
    let q := (snd G (Over.mk p)).left
    let b := k ≫ j ≫ (lift h y).left
    let r := i ≫ (lift g x).left
    let m := i ≫ (lift l x).left
    ∀ (ht : m ≫ a = b ≫ a) (hm : b ≫ q = r ≫ a) (hs : m ≫ q = r ≫ q),
      IsDescentCocycle b r m a q ht hm hs lin.pullbackIso.hom := by
  subst l
  have e : k ≫ j ≫ (lift h y).left = i ≫ (lift (d ≫ h) (g • x)).left := by
    rw [← Category.assoc, hn, Category.assoc, ← Over.comp_left, comp_lift, hg]
  rw [e]
  exact contact_gauge_cocycle lin i g (d ≫ h) x

/-- The trivial label acts idempotently by the cocycle. -/
theorem contact_label_unit {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} {p : X ⟶ S} [ModObj G (Over.mk p)] {M : X.Modules}
    (lin : CoherentLinearizationGeneral (G := G) p M)
    {U : Over S} {D : Scheme} (i : D ⟶ U.left) (x : U ⟶ Over.mk p)
    (g : U ⟶ G) (hg : g = 1) :
    let a := (ModObj.smul (M := G) (X := Over.mk p)).left
    let q := (snd G (Over.mk p)).left
    let u := i ≫ (lift g x).left
    ∃ e : u ≫ q = u ≫ a, IsDescentCocycle u u u a q rfl e rfl lin.pullbackIso.hom := by
  subst g
  intro a q u
  have e : u ≫ q = u ≫ a := by
    dsimp only [u, q, a]
    rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, lift_snd,
      ← Hom.smul_def, one_smul]
  have h := contact_gauge_cocycle lin i 1 1 x
  dsimp only at h
  rw [one_smul, one_mul] at h
  exact ⟨e, h rfl e rfl⟩

end HodgeAtoms

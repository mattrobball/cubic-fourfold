module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence

/-!
# Pulling back modules around a square

For a square of Deligne–Mumford stacks that commutes up to a 2-isomorphism, a map out of the
pullback of a module along one side induces a map between the pullbacks around the square. These
maps are compatible with pasting of squares and with changing the sides by 2-isomorphisms.
-/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {F X F' X' : StackInGroupoids.{u}}

/-- For a square with sides `g ≫ i` and `i' ≫ f` and a map `φ : f^* M ⟶ N` on `X'`, the induced
map `g^* i^* M ⟶ i'^* N` on `F'`. -/
def squarePullbackMap (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) {M : Mod(X)} {N : Mod(X')}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N) :
    (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj M) ⟶
      (dmModulePullback i' hX' hF').obj N :=
  (dmModulePullbackComp g i hF' hF hX).hom.app M ≫ (etalePullbackTwoIso hX hF' c).hom.app M ≫
    (dmModulePullbackComp i' f hF' hX' hX).inv.app M ≫ (dmModulePullback i' hX' hF').map φ

theorem squarePullbackMap_def (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) {M : Mod(X)} {N : Mod(X')}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N) :
    squarePullbackMap hF hX hF' hX' i f g i' c φ =
      (dmModulePullbackComp g i hF' hF hX).hom.app M ≫ (etalePullbackTwoIso hX hF' c).hom.app M ≫
        (dmModulePullbackComp i' f hF' hX' hX).inv.app M ≫
          (dmModulePullback i' hX' hF').map φ := by
  unfold squarePullbackMap
  rfl

/-- The induced map around a square is an isomorphism if the given map is one. -/
theorem isIso_squarePullbackMap (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) {M : Mod(X)} {N : Mod(X')}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N) [IsIso φ] :
    IsIso (squarePullbackMap hF hX hF' hX' i f g i' c φ) := by
  rw [squarePullbackMap_def]
  infer_instance

/-- Pullback along the identity 2-isomorphism is the identity. -/
private theorem etalePullbackTwoIso_refl {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    etalePullbackTwoIso hX hY (Iso.refl f) = Iso.refl _ := by
  have h := etalePullbackTwoIso_trans hX hY (Iso.refl f) (Iso.refl f)
  rw [Iso.refl_trans] at h
  ext M : 3
  have h' := congrArg (fun e => e.hom.app M) h
  simp only [Iso.trans_hom, NatTrans.comp_app] at h'
  have h'' := (Category.comp_id _).trans h'
  exact ((cancel_epi _).mp h'').symm

/-- Pullbacks along inverse 2-isomorphisms are inverse. -/
private theorem etalePullbackTwoIso_symm_comp {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f ≅ g) (M : Mod(X)) :
    (etalePullbackTwoIso hX hY α.symm).hom.app M ≫ (etalePullbackTwoIso hX hY α).hom.app M =
      𝟙 _ := by
  have h := etalePullbackTwoIso_trans hX hY α.symm α
  rw [Iso.symm_self_id, etalePullbackTwoIso_refl] at h
  exact (congrArg (fun e => e.hom.app M) h).symm

/-- The composite around two adjacent squares, from three associativity relations and two
whiskering relations. -/
private theorem square_chain {C : Type*} [Category* C]
    {x₀ x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ v u₁ u₂ s₁ s₂ s₃ : C}
    {a₀ : x₀ ⟶ x₁} {j₀ : x₁ ⟶ x₀} {a₁ : x₁ ⟶ x₂} {t₁ : x₀ ⟶ y₁} {a₂ : y₁ ⟶ y₂}
    {a₃ : y₂ ⟶ x₂} {k₃ : x₂ ⟶ y₂} {b₁ : y₁ ⟶ z₁} {a₂' : z₁ ⟶ z₂} {c₁ : y₂ ⟶ z₂}
    {t₂ : w₁ ⟶ z₁} {t₂' : z₁ ⟶ w₁} {e₁ : w₁ ⟶ w₂} {e₂ : w₂ ⟶ v} {k₂ : v ⟶ w₂}
    {a₄ : z₂ ⟶ v} {b₂ : w₁ ⟶ u₁} {e₃ : u₁ ⟶ u₂} {c₂ : w₂ ⟶ u₂} {t₃ : u₁ ⟶ s₁}
    {e₄ : u₂ ⟶ s₃} {s : s₁ ⟶ s₂} {a₅ : s₂ ⟶ s₃}
    (hj : j₀ ≫ a₀ = 𝟙 _) (hk₃ : a₃ ≫ k₃ = 𝟙 _) (hk₂ : e₂ ≫ k₂ = 𝟙 _) (ht : t₂' ≫ t₂ = 𝟙 _)
    (r₁ : a₀ ≫ a₁ = t₁ ≫ a₂ ≫ a₃) (wl : b₁ ≫ a₂' = a₂ ≫ c₁) (r₂ : e₁ ≫ e₂ = t₂ ≫ a₂' ≫ a₄)
    (wr : b₂ ≫ e₃ = e₁ ≫ c₂) (r₃ : e₃ ≫ e₄ = t₃ ≫ s ≫ a₅) :
    a₁ ≫ k₃ ≫ c₁ ≫ a₄ ≫ k₂ ≫ c₂ ≫ e₄ = j₀ ≫ t₁ ≫ b₁ ≫ t₂' ≫ b₂ ≫ t₃ ≫ s ≫ a₅ := by
  have h₁ : a₁ ≫ k₃ = j₀ ≫ t₁ ≫ a₂ := by
    rw [← Category.id_comp a₁, ← hj, Category.assoc, Category.assoc, reassoc_of% r₁, hk₃,
      Category.comp_id]
  have h₂ : a₂' ≫ a₄ ≫ k₂ = t₂' ≫ e₁ := by
    rw [← Category.id_comp a₂', ← ht, Category.assoc, Category.assoc, ← reassoc_of% r₂, hk₂,
      Category.comp_id]
  rw [reassoc_of% h₁, ← reassoc_of% wl, reassoc_of% h₂, ← reassoc_of% wr, r₃]

/-- The comparison of pullbacks along a pasted 2-isomorphism is the composite of the comparisons
along its five constituents. -/
private theorem etalePullbackTwoIso_paste {F F' F'' X X' X'' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF'' : IsDeligneMumford F'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) (c' : Cell(F'', X'; g'.vcomp i', i''.vcomp f'))
    (M : Mod(X)) :
    (etalePullbackTwoIso hX hF'' (pasteSquareCells c c')).hom.app M =
      (etalePullbackTwoIso hX hF'' (Pseudofunctor.StrongTrans.associator g' g i)).hom.app M ≫
        (etalePullbackTwoIso hX hF''
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g' c)).hom.app M ≫
        (etalePullbackTwoIso hX hF'' (Pseudofunctor.StrongTrans.associator g' i' f).symm).hom.app M ≫
        (etalePullbackTwoIso hX hF''
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' f)).hom.app M ≫
        (etalePullbackTwoIso hX hF'' (Pseudofunctor.StrongTrans.associator i'' f' f)).hom.app M := by
  unfold pasteSquareCells
  simp only [etalePullbackTwoIso_trans, Iso.trans_hom, NatTrans.comp_app, Category.assoc]

/-- The comparisons of pullbacks around two adjacent squares paste. -/
private theorem squareComparison_paste {F F' F'' X X' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hF'' : IsDeligneMumford F'')
    (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) (c' : Cell(F'', X'; g'.vcomp i', i''.vcomp f'))
    (M : Mod(X)) :
    (dmModulePullbackComp g' g hF'' hF' hF).inv.app ((dmModulePullback i hX hF).obj M) ≫
        (dmModulePullback g' hF' hF'').map ((dmModulePullbackComp g i hF' hF hX).hom.app M) ≫
        (dmModulePullback g' hF' hF'').map ((etalePullbackTwoIso hX hF' c).hom.app M) ≫
        (dmModulePullback g' hF' hF'').map ((dmModulePullbackComp i' f hF' hX' hX).inv.app M) ≫
        (dmModulePullbackComp g' i' hF'' hF' hX').hom.app ((dmModulePullback f hX hX').obj M) ≫
        (etalePullbackTwoIso hX' hF'' c').hom.app ((dmModulePullback f hX hX').obj M) ≫
        (dmModulePullbackComp i'' f' hF'' hX'' hX').inv.app ((dmModulePullback f hX hX').obj M) =
      (dmModulePullbackComp (g'.vcomp g) i hF'' hF hX).hom.app M ≫
        (etalePullbackTwoIso hX hF'' (Pseudofunctor.StrongTrans.associator g' g i)).hom.app M ≫
        (etalePullbackTwoIso hX hF''
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g' c)).hom.app M ≫
        (etalePullbackTwoIso hX hF'' (Pseudofunctor.StrongTrans.associator g' i' f).symm).hom.app M ≫
        (etalePullbackTwoIso hX hF''
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' f)).hom.app M ≫
        (etalePullbackTwoIso hX hF'' (Pseudofunctor.StrongTrans.associator i'' f' f)).hom.app M ≫
        (dmModulePullbackComp i'' (f'.vcomp f) hF'' hX'' hX).inv.app M ≫
        (dmModulePullback i'' hX'' hF'').map
          ((dmModulePullbackComp f' f hX'' hX' hX).inv.app M) :=
  square_chain (Iso.hom_inv_id_app (dmModulePullbackComp (g'.vcomp g) i hF'' hF hX) M)
    (((dmModulePullbackComp g i hF' hF hX).app M).inv_hom_id_map (dmModulePullback g' hF' hF''))
    (Iso.inv_hom_id_app (dmModulePullbackComp g' i' hF'' hF' hX')
      ((dmModulePullback f hX hX').obj M))
    (etalePullbackTwoIso_symm_comp hX hF'' (Pseudofunctor.StrongTrans.associator g' i' f) M)
    (dmModulePullbackComp_inv_associator hX hF hF' hF'' i g g' M)
    (dmModulePullbackComp_inv_whiskerLeft hX hF' hF'' c g' M)
    (dmModulePullbackComp_inv_associator hX hX' hF' hF'' f i' g' M)
    (dmModulePullbackComp_inv_whiskerRight hX hX' hF'' f c' M)
    (dmModulePullbackComp_inv_associator hX hX' hX'' hF'' f f' i'' M)

/-- Both sides of the pasting law, with the given maps moved to the end. -/
private theorem paste_end {C : Type*} [Category* C]
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₂ y₃ y₄ y₅ y₆ y₇ z₁ z₂ w₁ w₂ w₃ : C}
    {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {a₃ : x₂ ⟶ x₃} {a₄ : x₃ ⟶ x₄} {a₅ : x₄ ⟶ x₅} {a₆ : x₅ ⟶ x₆}
    {a₇ : x₆ ⟶ x₇} {b₁ : x₀ ⟶ y₁} {b₂ : y₁ ⟶ y₂} {b₃ : y₂ ⟶ y₃} {b₄ : y₃ ⟶ y₄} {b₅ : y₄ ⟶ y₅}
    {b₆ : y₅ ⟶ y₆} {b₇ : y₆ ⟶ y₇} {b₈ : y₇ ⟶ x₇}
    (h : a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ a₆ ≫ a₇ = b₁ ≫ b₂ ≫ b₃ ≫ b₄ ≫ b₅ ≫ b₆ ≫ b₇ ≫ b₈)
    {φ₄ : x₄ ⟶ w₁} {φ₅ : x₅ ⟶ w₂} {φ₆ : x₆ ⟶ w₃} {φ₇ : x₇ ⟶ z₁} {a₅' : w₁ ⟶ w₂} {a₆' : w₂ ⟶ w₃}
    {a₇' : w₃ ⟶ z₁} {k : z₁ ⟶ z₂} (n₁ : φ₄ ≫ a₅' = a₅ ≫ φ₅) (n₂ : φ₅ ≫ a₆' = a₆ ≫ φ₆)
    (n₃ : φ₆ ≫ a₇' = a₇ ≫ φ₇) :
    a₁ ≫ (a₂ ≫ a₃ ≫ a₄ ≫ φ₄) ≫ a₅' ≫ a₆' ≫ a₇' ≫ k =
      b₁ ≫ (b₂ ≫ b₃ ≫ b₄ ≫ b₅ ≫ b₆) ≫ b₇ ≫ b₈ ≫ φ₇ ≫ k := by
  have h' := congrArg (· ≫ φ₇ ≫ k) h
  simp only [Category.assoc] at h' ⊢
  rw [reassoc_of% n₁, reassoc_of% n₂, reassoc_of% n₃, h']

/-- The maps induced around two adjacent squares compose to the map induced around the outer
square. -/
theorem squarePullbackMap_paste {F'' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hF'' : IsDeligneMumford F'')
    (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (f' : StackInGroupoids.Hom X'' X') (g' : StackInGroupoids.Hom F'' F')
    (i'' : StackInGroupoids.Hom F'' X'')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) (c' : Cell(F'', X'; g'.vcomp i', i''.vcomp f'))
    {M : Mod(X)} {N : Mod(X')} {P : Mod(X'')}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N) (ψ : (dmModulePullback f' hX' hX'').obj N ⟶ P) :
    (dmModulePullbackComp g' g hF'' hF' hF).inv.app ((dmModulePullback i hX hF).obj M) ≫
        (dmModulePullback g' hF' hF'').map (squarePullbackMap hF hX hF' hX' i f g i' c φ) ≫
        squarePullbackMap hF' hX' hF'' hX'' i' f' g' i'' c' ψ =
      squarePullbackMap hF hX hF'' hX'' i (f'.vcomp f) (g'.vcomp g) i'' (pasteSquareCells c c')
        ((dmModulePullbackComp f' f hX'' hX' hX).inv.app M ≫
          (dmModulePullback f' hX' hX'').map φ ≫ ψ) := by
  rw [squarePullbackMap_def, squarePullbackMap_def, squarePullbackMap_def,
    etalePullbackTwoIso_paste hX hF'' i f g i' f' g' i'' c c' M]
  simp only [Functor.map_comp]
  exact paste_end (squareComparison_paste hF hX hF' hX' hF'' hX'' i f g i' f' g' i'' c c' M)
    ((dmModulePullbackComp g' i' hF'' hF' hX').hom.naturality φ)
    ((etalePullbackTwoIso hX' hF'' c').hom.naturality φ)
    ((dmModulePullbackComp i'' f' hF'' hX'' hX').inv.naturality φ)

/-- Changing the side of a square by a 2-isomorphism changes the given map by the comparison of
the two pullbacks. -/
theorem squarePullbackMap_whiskerLeft (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) {f₁ f₂ : StackInGroupoids.Hom X' X} (η : Cell(X', X; f₁, f₂))
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f₁)) {M : Mod(X)} {N : Mod(X')}
    (φ : (dmModulePullback f₂ hX hX').obj M ⟶ N) :
    squarePullbackMap hF hX hF' hX' i f₁ g i' c
        ((etalePullbackTwoIso hX hX' η).hom.app M ≫ φ) =
      squarePullbackMap hF hX hF' hX' i f₂ g i'
        (c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i' η) φ := by
  rw [squarePullbackMap_def, squarePullbackMap_def, etalePullbackTwoIso_trans, Iso.trans_hom,
    NatTrans.comp_app, Functor.map_comp, Category.assoc,
    ← Category.assoc ((dmModulePullbackComp i' f₁ hF' hX' hX).inv.app M),
    ← dmModulePullbackComp_inv_whiskerLeft hX hX' hF' η i' M, Category.assoc]

/-- Replacing the base side of a square by an equal map. -/
theorem squarePullbackMap_congr (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    {g₁ g₂ : StackInGroupoids.Hom F' F} (hg : g₁ = g₂) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g₁.vcomp i, i'.vcomp f)) {M : Mod(X)} {N : Mod(X')}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N) :
    squarePullbackMap hF hX hF' hX' i f g₁ i' c φ =
      (dmModulePullbackCongr hF hF' hg).hom.app ((dmModulePullback i hX hF).obj M) ≫
        squarePullbackMap hF hX hF' hX' i f g₂ i'
          (eqToIso (congrArg (fun k => k.vcomp i) hg.symm) ≪≫ c) φ := by
  subst hg
  rw [dmModulePullbackCongr_hom_app, eqToHom_refl, Category.id_comp, eqToIso_refl, Iso.refl_trans]

unseal dmModulePullback in
/-- The descended isomorphism of a pair of isomorphisms onto a common module is the first induced
map followed by the inverse of the second. -/
theorem fixedModuleDescentIso_hom_comp_squarePullbackMap
    {F X TF TX : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hTF : IsDeligneMumford TF) (hTX : IsDeligneMumford TX)
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : Cell(TF, X; p'.vcomp i, h.vcomp p)) (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
    {M : Mod(X)} {N : Mod(TX)}
    (pIso : (dmModulePullback p hX hTX).obj M ≅ N)
    (aIso : (dmModulePullback a hX hTX).obj M ≅ N) :
    (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M (pIso ≪≫ aIso.symm)).hom ≫
        squarePullbackMap hF hX hTF hTX i a a' h after aIso.hom =
      squarePullbackMap hF hX hTF hTX i p p' h before pIso.hom := by
  let S {q : StackInGroupoids.Hom TX X} {q' : StackInGroupoids.Hom TF F}
      (c : Cell(TF, X; q'.vcomp i, h.vcomp q)) :
      dmModulePullback i hX hF ⋙ dmModulePullback q' hF hTF ≅
        dmModulePullback q hX hTX ⋙ dmModulePullback h hTX hTF :=
    dmModulePullbackComp q' i hTF hF hX ≪≫
        Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hTF c) ≪≫
      (dmModulePullbackComp h q hTF hTX hX).symm
  have hdef : fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M
      (pIso ≪≫ aIso.symm) =
      (S before).app M ≪≫ (dmModulePullback h hTX hTF).mapIso (pIso ≪≫ aIso.symm) ≪≫
        ((S after).app M).symm :=
    fixedModuleDescentIso_def i h p a p' a' before after hX hF hTX hTF M (pIso ≪≫ aIso.symm)
  have hsq : ∀ {q : StackInGroupoids.Hom TX X} {q' : StackInGroupoids.Hom TF F}
      (c : Cell(TF, X; q'.vcomp i, h.vcomp q)) (φ : (dmModulePullback q hX hTX).obj M ⟶ N),
      squarePullbackMap hF hX hTF hTX i q q' h c φ =
        (S c).hom.app M ≫ (dmModulePullback h hTX hTF).map φ := by
    intro q q' c φ
    rw [squarePullbackMap_def, etalePullbackTwoIso_eq hX hTF c]
    simp only [S, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc]
  rw [hdef, hsq, hsq]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeAtoms

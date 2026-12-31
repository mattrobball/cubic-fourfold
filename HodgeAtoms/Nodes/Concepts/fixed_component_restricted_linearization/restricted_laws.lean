module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_faces
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.unit_law.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.module_unit_law

/-!
# Restriction of a linearization along a map of action groupoids

A linearization of a module on the target of a map of action groupoids, whose source has the
trivial action, restricts to a linearization of its pull-back.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}} {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}

private theorem cells_unit {C : Type*} [Category* C] {v y u w : C} (a : v = y) (b : y = v)
    {P : y ≅ u} {W : u ≅ w} {s : C} {Q : v ≅ s} {R : s ≅ w} (h : P ≪≫ W = eqToIso b ≪≫ Q ≪≫ R) :
    (eqToIso a ≪≫ P) ≪≫ W = Q ≪≫ R := by
  subst a
  simp only [eqToIso_refl, Iso.refl_trans] at h ⊢
  exact h

private theorem cells_first {C : Type*} [Category* C] {x y z u w v : C} (a : x = y) (b : y = z)
    {P : z ≅ u} {W : u ≅ w} {d : z = v} {Q : v ≅ w} (h : P ≪≫ W = eqToIso d ≪≫ Q) (c : x = v) :
    eqToIso a ≪≫ (eqToIso b ≪≫ P) ≪≫ W = eqToIso c ≪≫ Q := by
  subst a b d
  simp only [eqToIso_refl, Iso.refl_trans] at h ⊢
  exact h

private theorem cells_second {C : Type*} [Category* C] {y z u w : C}
    {P₁ : y ≅ u} {W : w ≅ u} {P₂ : z ≅ w} {d : z = y} (h : P₂ ≪≫ W = eqToIso d ≪≫ P₁)
    (a : z = y) : eqToIso a ≪≫ P₁ ≪≫ W.symm = P₂ := by
  subst a
  simp only [eqToIso_refl, Iso.refl_trans] at h ⊢
  rw [← h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

private theorem cells_third {C : Type*} [Category* C] {y z u w v : C} (a : v = y) (b : y = z)
    {P₂ : z ≅ u} {W : w ≅ u} {P₀ : v ≅ w} {d : v = z} (h : P₀ ≪≫ W = eqToIso d ≪≫ P₂) :
    eqToIso a ≪≫ (eqToIso b ≪≫ P₂) ≪≫ W.symm = P₀ := by
  subst a b
  simp only [eqToIso_refl, Iso.refl_trans] at h ⊢
  rw [← h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- The pasting of a square whose left edge is replaced by an equal map. -/
private theorem pasteSquareCells_eqc_left {F X F' X' F'' X'' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {q q' : StackInGroupoids.Hom F' F} (e : q = q') {i' : StackInGroupoids.Hom F' X'}
    {g' : StackInGroupoids.Hom F'' F'} {f' : StackInGroupoids.Hom X'' X'}
    {i'' : StackInGroupoids.Hom F'' X''}
    (c : Cell(F', X; q'.vcomp i, i'.vcomp f))
    (c' : Cell(F'', X'; g'.vcomp i', i''.vcomp f')) :
    pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) e) ≪≫ c) c' =
      eqc (congrArg (fun k => (g'.vcomp k).vcomp i) e) ≪≫ pasteSquareCells c c' := by
  subst e
  simp only [eqToIso_refl, Iso.refl_trans]

/-- The descended isomorphism is unchanged, up to the identification of its source, when the
projection of the source is replaced by an equal map. -/
private theorem fixedModuleDescentIso_eqc_left {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) {q p' : StackInGroupoids.Hom TF F}
    (a' : StackInGroupoids.Hom TF F) (e : q = p')
    (before : Cell(TF, X; p'.vcomp i, h.vcomp p))
    (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hTX : IsDeligneMumford TX)
    (hTF : IsDeligneMumford TF) (M : Mod(X))
    (δ : (dmModulePullback p hX hTX).obj M ≅ (dmModulePullback a hX hTX).obj M) :
    HEq (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M δ).hom
        (fixedModuleDescentIso i h p a q a' (eqc (congrArg (fun k => k.vcomp i) e) ≪≫ before)
          after hX hF hTX hTF M (δ ≪≫ (Iso.refl _).symm)).hom ∧
      HEq (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M δ).inv
        (fixedModuleDescentIso i h p a q a' (eqc (congrArg (fun k => k.vcomp i) e) ≪≫ before)
          after hX hF hTX hTF M (δ ≪≫ (Iso.refl _).symm)).inv := by
  subst e
  simp only [eqToIso_refl, Iso.refl_trans, Iso.refl_symm, Iso.trans_refl]
  exact ⟨HEq.rfl, HEq.rfl⟩


private theorem whisker_eqc_symm {A B X : StackInGroupoids.{u}} (j : StackInGroupoids.Hom A B)
    {f g : StackInGroupoids.Hom B X} (e : f = g) :
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j (eqc e.symm) =
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j (eqc e)).symm := by
  apply Iso.ext
  subst e
  simp

section Cells

variable {F X TF TX TTF TTX : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {h : StackInGroupoids.Hom TF TX}
    {hh : StackInGroupoids.Hom TTF TTX}
    {p a : StackInGroupoids.Hom TX X} {p' a' : StackInGroupoids.Hom TF F}
    {uF : StackInGroupoids.Hom F TF} {uX : StackInGroupoids.Hom X TX}
    {d₀ d₁ d₂ : StackInGroupoids.Hom TTX TX} {e₀ e₁ e₂ : StackInGroupoids.Hom TTF TF}
    {before : Cell(TF, X; p'.vcomp i, h.vcomp p)}
    {after : Cell(TF, X; a'.vcomp i, h.vcomp a)}
    {cu : Cell(F, TX; uF.vcomp h, i.vcomp uX)}
    {c₀ : Cell(TTF, TX; e₀.vcomp h, hh.vcomp d₀)}
    {c₁ : Cell(TTF, TX; e₁.vcomp h, hh.vcomp d₁)}
    {c₂ : Cell(TTF, TX; e₂.vcomp h, hh.vcomp d₂)}
    {Hp : uX.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ha : uX.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ep : uF.vcomp p' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {Ea : uF.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {H₀₁ : d₁.vcomp p = d₀.vcomp p} {H₀₂ : d₀.vcomp a = d₂.vcomp p}
    {H₂₁ : d₂.vcomp a = d₁.vcomp a}
    {E₀₁ : e₁.vcomp p' = e₀.vcomp p'} {E₀₂ : e₀.vcomp a' = e₂.vcomp p'}
    {E₂₁ : e₂.vcomp a' = e₁.vcomp a'}

/-- The unit cell equation when the two source maps agree. -/
private theorem unitCells (C : CoherentActionCells (i := i) (hh := hh) before after cu c₀ c₁ c₂
      Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁) (e : a' = p') :
    pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) e) ≪≫ before) cu ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqc Hp) =
      pasteSquareCells after cu ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqc Ha) := by
  subst e
  have h := C.unit
  simp only [eqToIso_refl, Iso.refl_trans] at h ⊢
  exact h

/-- The three face equations when the two source maps agree. -/
private theorem cocycleCells (C : CoherentActionCells (i := i) (hh := hh) before after cu c₀ c₁ c₂
      Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁) (e : a' = p')
    (r₁ : e₁.vcomp a' = e₀.vcomp a') (r₂ : e₁.vcomp a' = e₂.vcomp a')
    (r₃ : e₂.vcomp a' = e₀.vcomp a') :
    eqToIso (congrArg (fun k => k.vcomp i) r₁.symm) ≪≫
        pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) e) ≪≫ before) c₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₁) =
      pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) e) ≪≫ before) c₀ ∧
    eqToIso (congrArg (fun k => k.vcomp i) r₂.symm) ≪≫ pasteSquareCells after c₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₂₁.symm) =
      pasteSquareCells after c₂ ∧
    eqToIso (congrArg (fun k => k.vcomp i) r₃.symm) ≪≫
        pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) e) ≪≫ before) c₂ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₂.symm) =
      pasteSquareCells after c₀ := by
  subst e
  have t₁ := C.first
  have t₂ := C.second
  have t₃ := C.third
  rw [whisker_eqc_symm hh H₂₁, whisker_eqc_symm hh H₀₂]
  simp only [eqToIso_refl, Iso.refl_trans]
  refine ⟨?_, ?_, ?_⟩
  · rw [t₁, ← Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.refl_trans]
  · exact cells_second t₃ _
  · exact cells_second t₂ _

end Cells

variable {DX TX : StackInGroupoids.{u}}

open RestrictedModule

/-- The descended isomorphism of a linearization satisfies the unit law. -/
theorem restrictedUnitLaw
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (actF : DmStackGroupAction (G := G) F toBaseF) (p a : StackInGroupoids.Hom DX X) (v : StackInGroupoids.Hom X DX)
    (m b r : StackInGroupoids.Hom TX DX)
    (hDF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hDX : IsDeligneMumford DX)
    (hTF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (hTX : IsDeligneMumford TX)
    (hsmul : actF.smul = groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)
    (i : StackInGroupoids.Hom F X)
    (h : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBaseF⟩).X
      DX)
    (hh : StackInGroupoids.Hom (tripDom (G := G) toBaseF) TX)
    (before : Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩).vcomp i,
      h.vcomp p))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      actF.smul.vcomp i, h.vcomp a))
    (cu : Cell(F, DX;
      actF.unitMap.vcomp h, i.vcomp v))
    (c₀ : Cell(tripDom (G := G) toBaseF, DX;
      actF.faceDrop.vcomp h, hh.vcomp r))
    (c₁ : Cell(tripDom (G := G) toBaseF, DX;
      actF.mulWhisker.vcomp h, hh.vcomp m))
    (c₂ : Cell(tripDom (G := G) toBaseF, DX;
      (actF.assoc.vcomp actF.actWhisker).vcomp h, hh.vcomp b))
    {Hp : v.vcomp p =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ha : v.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ep : actF.unitMap.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) =
      Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {Ea : actF.unitMap.vcomp actF.smul = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {H₀₁ : m.vcomp p =
      r.vcomp p}
    {H₀₂ : r.vcomp a = b.vcomp
      p}
    {H₂₁ : b.vcomp a = m.vcomp a}
    {E₀₁ : actF.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) =
      actF.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)}
    {E₀₂ : actF.faceDrop.vcomp actF.smul = (actF.assoc.vcomp actF.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)}
    {E₂₁ : (actF.assoc.vcomp actF.actWhisker).vcomp actF.smul = actF.mulWhisker.vcomp actF.smul}
    (C : CoherentActionCells (i := i) (hh := hh) before after cu c₀ c₁ c₂ Hp Ha Ep Ea
      H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁)
    (M : Mod(X)) (lin : (dmModulePullback p hX hDX).obj M ≅ (dmModulePullback a hX hDX).obj M)
    (hlaw : (dmModulePullbackId hX).inv.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hX).obj M) Hp.symm) ≫
      (dmModulePullbackComp v
        p
        hX hDX hX).inv.app M ≫
      (dmModulePullback v hDX hX).map lin.hom ≫
      (dmModulePullbackComp v a hX hDX hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hX).obj M) Ha) ≫
      (dmModulePullbackId hX).hom.app M = 𝟙 M) :
    twoTermUnitLaw S G hF actF hDF (fixedModuleDescentIso i h p
      a (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
      hX hF hDX hDF M lin) := by
  have conv := fixedModuleDescentIso_eqc_left i h
    p a actF.smul hsmul before after
    hX hF hDX hDF M lin
  refine twoTermUnitLaw_of_fixedModuleDescentIso hF hX actF hDF hDX i
    (M := M) (N := (dmModulePullback a hX hDX).obj M)
    (P := (dmModulePullback v hDX hX).obj ((dmModulePullback a hX hDX).obj M))
    _ (q := actF.smul) (v := actF.unitMap) rfl rfl hsmul h
    p a
    (eqc (congrArg (fun k => k.vcomp i) hsmul) ≪≫ before) after v cu
    (o := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) (eqc Hp) (eqc Ha) ?_
    lin (Iso.refl _) ?_ (𝟙 _) ?_
  · exact unitCells C hsmul
  · exact conv.1
  · exact unit_step hX p a v hDX M lin Hp Ha hlaw

/-- The descended isomorphism of a linearization satisfies the cocycle law. -/
theorem restrictedCocycleLaw
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (actF : DmStackGroupAction (G := G) F toBaseF) (p a : StackInGroupoids.Hom DX X) (v : StackInGroupoids.Hom X DX)
    (m b r : StackInGroupoids.Hom TX DX)
    (hDF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hDX : IsDeligneMumford DX)
    (hTF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (hTX : IsDeligneMumford TX)
    (hsmul : actF.smul = groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)
    (i : StackInGroupoids.Hom F X)
    (h : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBaseF⟩).X
      DX)
    (hh : StackInGroupoids.Hom (tripDom (G := G) toBaseF) TX)
    (before : Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩).vcomp i,
      h.vcomp p))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      actF.smul.vcomp i, h.vcomp a))
    (cu : Cell(F, DX;
      actF.unitMap.vcomp h, i.vcomp v))
    (c₀ : Cell(tripDom (G := G) toBaseF, DX;
      actF.faceDrop.vcomp h, hh.vcomp r))
    (c₁ : Cell(tripDom (G := G) toBaseF, DX;
      actF.mulWhisker.vcomp h, hh.vcomp m))
    (c₂ : Cell(tripDom (G := G) toBaseF, DX;
      (actF.assoc.vcomp actF.actWhisker).vcomp h, hh.vcomp b))
    {Hp : v.vcomp p =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ha : v.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ep : actF.unitMap.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) =
      Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {Ea : actF.unitMap.vcomp actF.smul = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {H₀₁ : m.vcomp p =
      r.vcomp p}
    {H₀₂ : r.vcomp a = b.vcomp
      p}
    {H₂₁ : b.vcomp a = m.vcomp a}
    {E₀₁ : actF.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) =
      actF.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)}
    {E₀₂ : actF.faceDrop.vcomp actF.smul = (actF.assoc.vcomp actF.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)}
    {E₂₁ : (actF.assoc.vcomp actF.actWhisker).vcomp actF.smul = actF.mulWhisker.vcomp actF.smul}
    (C : CoherentActionCells (i := i) (hh := hh) before after cu c₀ c₁ c₂ Hp Ha Ep Ea
      H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁)
    (M : Mod(X)) (lin : (dmModulePullback p hX hDX).obj M ≅ (dmModulePullback a hX hDX).obj M)
    (hlaw : (dmModulePullbackComp m a hTX hDX hX).inv.app M ≫
      (dmModulePullback m hDX hTX).map lin.inv ≫
      (dmModulePullbackComp m
        p
        hTX hDX hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M)
        H₀₁) =
    (eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁.symm) ≫
        (dmModulePullbackComp b
          a hTX hDX hX).inv.app M ≫
        (dmModulePullback b
          hDX hTX).map lin.inv ≫
        (dmModulePullbackComp b
          p
          hTX hDX hX).hom.app M) ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M)
        H₀₂.symm) ≫
      ((dmModulePullbackComp r a hTX hDX hX).inv.app M ≫
        (dmModulePullback r hDX hTX).map lin.inv ≫
        (dmModulePullbackComp r
          p
          hTX hDX hX).hom.app M)) :
    twoTermCocycleLaw S G hF actF hDF hTF (fixedModuleDescentIso i h p
      a (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
      hX hF hDX hDF M lin) := by
  have conv := fixedModuleDescentIso_eqc_left i h
    p a actF.smul hsmul before after
    hX hF hDX hDF M lin
  have e₁ : actF.mulWhisker.vcomp actF.smul = actF.faceDrop.vcomp actF.smul := by
    rw [hsmul]
    exact E₀₁
  have e₃ : (actF.assoc.vcomp actF.actWhisker).vcomp actF.smul =
      actF.faceDrop.vcomp actF.smul := by
    rw [E₀₂, hsmul]
  obtain ⟨t₁, t₂, t₃⟩ := cocycleCells C hsmul e₁ E₂₁.symm e₃
  refine twoTermCocycleLaw_of_fixedModuleDescentIso hF hX actF hDF hDX hTF hTX i
    (M := M) (N := (dmModulePullback a hX hDX).obj M)
    (P := (dmModulePullback (m.vcomp a) hX hTX).obj M)
    _ (q := actF.smul) (m := actF.mulWhisker) (b := actF.assoc.vcomp actF.actWhisker)
    (r := actF.faceDrop) rfl rfl rfl rfl hsmul h
    p a
    (eqc (congrArg (fun k => k.vcomp i) hsmul) ≪≫ before) after hh
    (mX := m) (bX := b) (rX := r)
    c₁ c₂ c₀ e₁ E₂₁.symm e₃ (eqc H₀₁) (eqc H₂₁.symm) (eqc H₀₂.symm) ?_ ?_ ?_
    lin (Iso.refl _) ?_
    ((dmModulePullbackComp m a hTX hDX hX).hom.app M)
    ((dmModulePullbackComp b a hTX hDX hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁))
    ((dmModulePullbackComp r a hTX hDX hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₀₂) ≫
      (dmModulePullbackComp b
        p hTX hDX hX).inv.app M ≫
      (dmModulePullback b hDX hTX).map lin.hom ≫
      (dmModulePullbackComp b a hTX hDX hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁)) ?_ ?_ ?_
  · exact t₁
  · exact t₂
  · exact t₃
  · exact conv.2
  · exact cocycle_step₁ hX p a m b r hDX hTX M lin H₀₁ H₀₂ H₂₁ hlaw
  · exact cocycle_step₂ hX a m b hDX hTX M H₂₁
  · exact cocycle_step₃ hX p a m b r hDX hTX M lin H₀₂ H₂₁


variable {H : Over S} [GrpObj H]

end HodgeAtoms

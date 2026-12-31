module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.common_target_cocycle
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

/-!
# The unit and cocycle laws of a descended isomorphism from compared maps
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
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

/-- Two pasted squares that differ by a 2-isomorphism of the lower maps and an equality of the
upper maps induce the same map, when the maps of modules correspond. -/
theorem squarePullbackMap_compare
    {F X D X' T X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
    (hX' : IsDeligneMumford X') (hT : IsDeligneMumford T) (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (q : StackInGroupoids.Hom D F) (j : StackInGroupoids.Hom D X')
    {k₁ k₂ : StackInGroupoids.Hom X' X}
    (c₁ : Cell(D, X; q.vcomp i, j.vcomp k₁)) (c₂ : Cell(D, X; q.vcomp i, j.vcomp k₂))
    {m r : StackInGroupoids.Hom T D} {m' r' : StackInGroupoids.Hom X'' X'}
    (i'' : StackInGroupoids.Hom T X'')
    (c₁' : Cell(T, X'; m.vcomp j, i''.vcomp m')) (c₂' : Cell(T, X'; r.vcomp j, i''.vcomp r'))
    (e : m.vcomp q = r.vcomp q) (η : Cell(X'', X; m'.vcomp k₁, r'.vcomp k₂))
    (hcell : eqToIso (congrArg (fun k => k.vcomp i) e.symm) ≪≫ pasteSquareCells c₁ c₁' ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η = pasteSquareCells c₂ c₂')
    {M : Mod(X)} {N : Mod(X')} {P : Mod(X'')}
    (φ₁ : (dmModulePullback k₁ hX hX').obj M ⟶ N) (φ₂ : (dmModulePullback k₂ hX hX').obj M ⟶ N)
    (ψ₁ : (dmModulePullback m' hX' hX'').obj N ⟶ P) (ψ₂ : (dmModulePullback r' hX' hX'').obj N ⟶ P)
    (hφ : (dmModulePullbackComp m' k₁ hX'' hX' hX).inv.app M ≫
        (dmModulePullback m' hX' hX'').map φ₁ ≫ ψ₁ =
      (etalePullbackTwoIso hX hX'' η).hom.app M ≫
        (dmModulePullbackComp r' k₂ hX'' hX' hX).inv.app M ≫
          (dmModulePullback r' hX' hX'').map φ₂ ≫ ψ₂) :
    (dmModulePullbackComp m q hT hD hF).inv.app ((dmModulePullback i hX hF).obj M) ≫
        (dmModulePullback m hD hT).map (squarePullbackMap hF hX hD hX' i k₁ q j c₁ φ₁) ≫
          squarePullbackMap hD hX' hT hX'' j m' m i'' c₁' ψ₁ =
      (dmModulePullbackCongr hF hT e).hom.app ((dmModulePullback i hX hF).obj M) ≫
        (dmModulePullbackComp r q hT hD hF).inv.app ((dmModulePullback i hX hF).obj M) ≫
          (dmModulePullback r hD hT).map (squarePullbackMap hF hX hD hX' i k₂ q j c₂ φ₂) ≫
            squarePullbackMap hD hX' hT hX'' j r' r i'' c₂' ψ₂ := by
  rw [squarePullbackMap_paste, squarePullbackMap_paste, hφ, squarePullbackMap_whiskerLeft,
    squarePullbackMap_congr hF hX hT hX'' i (r'.vcomp k₂) e, hcell]

/-- If a functor sends two isomorphisms to maps that agree after a monomorphism, it sends their
quotient to the identity. -/
theorem map_trans_symm_hom_eq_id {C D : Type*} [Category* C] [Category* D] (Φ : C ⥤ D) {A B : C}
    {P : D} (b₁ b₂ : A ≅ B) (d : Φ.obj B ⟶ P) [Mono d]
    (h : Φ.map b₁.hom ≫ d = Φ.map b₂.hom ≫ d) : Φ.map (b₁ ≪≫ b₂.symm).hom = 𝟙 _ := by
  rw [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, (cancel_mono d).mp h, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id]

/-- Two 2-isomorphisms that agree after whiskering differ by the whiskered quotient. -/
private theorem whisker_quotient {B : Type*} [Bicategory B] {a b c : B} (i : a ⟶ b) {w : a ⟶ c}
    {f₁ f₂ f₃ : b ⟶ c} (c₁ : w ≅ i ≫ f₁) (c₂ : w ≅ i ≫ f₂) (η₁ : f₁ ≅ f₃) (η₂ : f₂ ≅ f₃)
    (h : c₁ ≪≫ Bicategory.whiskerLeftIso i η₁ = c₂ ≪≫ Bicategory.whiskerLeftIso i η₂) :
    c₂ ≪≫ Bicategory.whiskerLeftIso i (η₂ ≪≫ η₁.symm) = c₁ := by
  have h' : c₂.hom ≫ i ◁ η₂.hom = c₁.hom ≫ i ◁ η₁.hom := (congrArg Iso.hom h).symm
  apply Iso.ext
  change c₂.hom ≫ i ◁ (η₂.hom ≫ η₁.inv) = c₁.hom
  rw [Bicategory.whiskerLeft_comp, ← Category.assoc, h', Category.assoc,
    ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id]

/-- Two squares that agree after 2-isomorphisms of their lower maps with one map differ by the
quotient of these 2-isomorphisms. -/
theorem cell_whisker_quotient {A B X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom A B)
    {w : StackInGroupoids.Hom A X} {f₁ f₂ f₃ : StackInGroupoids.Hom B X}
    (c₁ : Cell(A, X; w, i.vcomp f₁)) (c₂ : Cell(A, X; w, i.vcomp f₂))
    (η₁ : Cell(B, X; f₁, f₃)) (η₂ : Cell(B, X; f₂, f₃))
    (h : c₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i η₁ = c₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i η₂) :
    c₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (η₂ ≪≫ η₁.symm) = c₁ :=
  whisker_quotient (B := SchPseudofunctor.{u}) i c₁ c₂ η₁ η₂ h

/-- The descended isomorphism is the quotient of the maps induced around the two squares. -/
theorem fixedModuleDescentIso_eq_trans_symm
    {F X TF TX : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hTF : IsDeligneMumford TF) (hTX : IsDeligneMumford TX)
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : Cell(TF, X; p'.vcomp i, h.vcomp p)) (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
    {M : Mod(X)} {N : Mod(TX)}
    (pIso : (dmModulePullback p hX hTX).obj M ≅ N)
    (aIso : (dmModulePullback a hX hTX).obj M ≅ N) :
    haveI := isIso_squarePullbackMap hF hX hTF hTX i p p' h before pIso.hom
    haveI := isIso_squarePullbackMap hF hX hTF hTX i a a' h after aIso.hom
    fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M (pIso ≪≫ aIso.symm) =
      asIso (squarePullbackMap hF hX hTF hTX i p p' h before pIso.hom) ≪≫
        (asIso (squarePullbackMap hF hX hTF hTX i a a' h after aIso.hom)).symm := by
  haveI := isIso_squarePullbackMap hF hX hTF hTX i p p' h before pIso.hom
  haveI := isIso_squarePullbackMap hF hX hTF hTX i a a' h after aIso.hom
  apply Iso.ext
  refine (Iso.eq_comp_inv _).mpr ?_
  exact fixedModuleDescentIso_hom_comp_squarePullbackMap hF hX hTF hTX i h p a p' a' before after
    pIso aIso

/-- The descended isomorphism pulls back to the identity along a map on which the two squares and
the two isomorphisms of modules agree. -/
theorem map_fixedModuleDescentIso_eq_id
    {F X D X' T X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
    (hX' : IsDeligneMumford X') (hT : IsDeligneMumford T) (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (q : StackInGroupoids.Hom D F) (j : StackInGroupoids.Hom D X')
    (p a : StackInGroupoids.Hom X' X)
    (before : Cell(D, X; q.vcomp i, j.vcomp p)) (after : Cell(D, X; q.vcomp i, j.vcomp a))
    (v : StackInGroupoids.Hom T D) (v' : StackInGroupoids.Hom X'' X')
    (i'' : StackInGroupoids.Hom T X'') (cv : Cell(T, X'; v.vcomp j, i''.vcomp v'))
    (η : Cell(X'', X; v'.vcomp a, v'.vcomp p))
    (hcell : pasteSquareCells after cv ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η =
      pasteSquareCells before cv)
    {M : Mod(X)} {N : Mod(X')} {P : Mod(X'')}
    (pIso : (dmModulePullback p hX hX').obj M ≅ N) (aIso : (dmModulePullback a hX hX').obj M ≅ N)
    (d : (dmModulePullback v' hX' hX'').obj N ⟶ P) [IsIso d]
    (hφ : (dmModulePullbackComp v' a hX'' hX' hX).inv.app M ≫
        (dmModulePullback v' hX' hX'').map aIso.hom ≫ d =
      (etalePullbackTwoIso hX hX'' η).hom.app M ≫
        (dmModulePullbackComp v' p hX'' hX' hX).inv.app M ≫
          (dmModulePullback v' hX' hX'').map pIso.hom ≫ d) :
    (dmModulePullback v hD hT).map (fixedModuleDescentIso i j p a q q before after hX hF hX' hD M
      (pIso ≪≫ aIso.symm)).hom = 𝟙 _ := by
  haveI := isIso_squarePullbackMap hF hX hD hX' i p q j before pIso.hom
  haveI := isIso_squarePullbackMap hF hX hD hX' i a q j after aIso.hom
  haveI := isIso_squarePullbackMap hD hX' hT hX'' j v' v i'' cv d
  have h := squarePullbackMap_compare hF hX hD hX' hT hX'' i q j after before i'' cv cv rfl η
    ((Iso.refl_trans _).trans hcell) aIso.hom pIso.hom d d hφ
  rw [dmModulePullbackCongr_hom_app, eqToHom_refl, Category.id_comp, cancel_epi] at h
  rw [fixedModuleDescentIso_eq_trans_symm]
  exact map_trans_symm_hom_eq_id _ _ _ (squarePullbackMap hD hX' hT hX'' j v' v i'' cv d) h.symm

/-- The cocycle law for a descended isomorphism of a pullback of a module, for an action that is
the projection: it is enough to compare the isomorphisms of modules before the pullback. -/
theorem twoTermCocycleLaw_of_fixedModuleDescentIso {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F X X' X'' : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack S)}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) F toBase)
    (hD : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBase⟩).X)
    (hX' : IsDeligneMumford X')
    (hT : IsDeligneMumford (tripDom (G := G) toBase)) (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) {M : Mod(X)} {N : Mod(X')} {P : Mod(X'')}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
        hF hD).obj ((dmModulePullback i hX hF).obj M) ≅
      (dmModulePullback action.smul hF hD).obj ((dmModulePullback i hX hF).obj M))
    {q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X F}
    {m b r : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (groupSchemeActionProduct G ⟨F, toBase⟩).X}
    (hm : m = action.mulWhisker) (hb : b = action.assoc.vcomp action.actWhisker)
    (hr : r = action.faceDrop) (hs : q = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
    (j : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X X')
    (p a : StackInGroupoids.Hom X' X)
    (before : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp p))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp a))
    (i'' : StackInGroupoids.Hom (tripDom (G := G) toBase) X'')
    {mX bX rX : StackInGroupoids.Hom X'' X'}
    (cm : Cell(tripDom (G := G) toBase, X'; m.vcomp j, i''.vcomp mX))
    (cb : Cell(tripDom (G := G) toBase, X'; b.vcomp j, i''.vcomp bX))
    (cr : Cell(tripDom (G := G) toBase, X'; r.vcomp j, i''.vcomp rX))
    (e₁ : m.vcomp q = r.vcomp q) (e₂ : m.vcomp q = b.vcomp q) (e₃ : b.vcomp q = r.vcomp q)
    (η₁ : Cell(X'', X; mX.vcomp p, rX.vcomp p)) (η₂ : Cell(X'', X; mX.vcomp a, bX.vcomp a))
    (η₃ : Cell(X'', X; bX.vcomp p, rX.vcomp a))
    (hcell₁ : eqToIso (congrArg (fun k => k.vcomp i) e₁.symm) ≪≫ pasteSquareCells before cm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₁ = pasteSquareCells before cr)
    (hcell₂ : eqToIso (congrArg (fun k => k.vcomp i) e₂.symm) ≪≫ pasteSquareCells after cm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₂ = pasteSquareCells after cb)
    (hcell₃ : eqToIso (congrArg (fun k => k.vcomp i) e₃.symm) ≪≫ pasteSquareCells before cb ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₃ = pasteSquareCells after cr)
    (pIso : (dmModulePullback p hX hX').obj M ≅ N) (aIso : (dmModulePullback a hX hX').obj M ≅ N)
    (hlin : HEq lin.inv (fixedModuleDescentIso i j p a q q before after hX hF hX' hD M
      (pIso ≪≫ aIso.symm)).inv)
    (dm : (dmModulePullback mX hX' hX'').obj N ⟶ P) (db : (dmModulePullback bX hX' hX'').obj N ⟶ P)
    (dr : (dmModulePullback rX hX' hX'').obj N ⟶ P) [IsIso dr]
    (h₁ : (dmModulePullbackComp mX p hX'' hX' hX).inv.app M ≫
        (dmModulePullback mX hX' hX'').map pIso.hom ≫ dm =
      (etalePullbackTwoIso hX hX'' η₁).hom.app M ≫
        (dmModulePullbackComp rX p hX'' hX' hX).inv.app M ≫
          (dmModulePullback rX hX' hX'').map pIso.hom ≫ dr)
    (h₂ : (dmModulePullbackComp mX a hX'' hX' hX).inv.app M ≫
        (dmModulePullback mX hX' hX'').map aIso.hom ≫ dm =
      (etalePullbackTwoIso hX hX'' η₂).hom.app M ≫
        (dmModulePullbackComp bX a hX'' hX' hX).inv.app M ≫
          (dmModulePullback bX hX' hX'').map aIso.hom ≫ db)
    (h₃ : (dmModulePullbackComp bX p hX'' hX' hX).inv.app M ≫
        (dmModulePullback bX hX' hX'').map pIso.hom ≫ db =
      (etalePullbackTwoIso hX hX'' η₃).hom.app M ≫
        (dmModulePullbackComp rX a hX'' hX' hX).inv.app M ≫
          (dmModulePullback rX hX' hX'').map aIso.hom ≫ dr) :
    twoTermCocycleLaw S G hF action hD hT lin := by
  haveI := isIso_squarePullbackMap hF hX hD hX' i p q j before pIso.hom
  haveI := isIso_squarePullbackMap hF hX hD hX' i a q j after aIso.hom
  haveI := isIso_squarePullbackMap hD hX' hT hX'' j rX r i'' cr dr
  rw [fixedModuleDescentIso_eq_trans_symm] at hlin
  exact twoTermCocycleLaw_of_common_target hF action hD hT lin hm hb hr hs hq _ _ hlin
    (squarePullbackMap hD hX' hT hX'' j mX m i'' cm dm)
    (squarePullbackMap hD hX' hT hX'' j bX b i'' cb db)
    (squarePullbackMap hD hX' hT hX'' j rX r i'' cr dr) e₁ e₂ e₃
    (squarePullbackMap_compare hF hX hD hX' hT hX'' i q j before before i'' cm cr e₁ η₁ hcell₁
      pIso.hom pIso.hom dm dr h₁)
    (squarePullbackMap_compare hF hX hD hX' hT hX'' i q j after after i'' cm cb e₂ η₂ hcell₂
      aIso.hom aIso.hom dm db h₂)
    (squarePullbackMap_compare hF hX hD hX' hT hX'' i q j before after i'' cb cr e₃ η₃ hcell₃
      pIso.hom aIso.hom db dr h₃)

end HodgeAtoms

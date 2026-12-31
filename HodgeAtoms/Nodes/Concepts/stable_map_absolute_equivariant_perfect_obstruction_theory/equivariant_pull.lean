module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_restriction
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_average_transport

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance high] smallEtaleHasDerivedCategory
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

/-- Strictly commuting squares at the unit and all faces give coherent
action cells for restriction of an equivariant complex. -/
theorem CoherentActionCells_of_eq
    {F X TF TX TTF TTX : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {h : StackInGroupoids.Hom TF TX}
    {hh : StackInGroupoids.Hom TTF TTX}
    {p a : StackInGroupoids.Hom TX X} {p' a' : StackInGroupoids.Hom TF F}
    {uF : StackInGroupoids.Hom F TF} {uX : StackInGroupoids.Hom X TX}
    {d₀ d₁ d₂ : StackInGroupoids.Hom TTX TX} {e₀ e₁ e₂ : StackInGroupoids.Hom TTF TF}
    (b : p'.vcomp i = h.vcomp p) (a₀ : a'.vcomp i = h.vcomp a)
    (u₀ : uF.vcomp h = i.vcomp uX)
    (f₀ : e₀.vcomp h = hh.vcomp d₀) (f₁ : e₁.vcomp h = hh.vcomp d₁)
    (f₂ : e₂.vcomp h = hh.vcomp d₂)
    (Hp : uX.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ha : uX.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ep : uF.vcomp p' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (Ea : uF.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (H₀₁ : d₁.vcomp p = d₀.vcomp p) (H₀₂ : d₀.vcomp a = d₂.vcomp p)
    (H₂₁ : d₂.vcomp a = d₁.vcomp a)
    (E₀₁ : e₁.vcomp p' = e₀.vcomp p') (E₀₂ : e₀.vcomp a' = e₂.vcomp p')
    (E₂₁ : e₂.vcomp a' = e₁.vcomp a') :
    CoherentActionCells (eqc b) (eqc a₀) (eqc u₀) (eqc f₀) (eqc f₁) (eqc f₂)
      Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ := by
  have hwl : ∀ {A B C : StackInGroupoids.{u}} (q : StackInGroupoids.Hom A B)
      {b₁ b₂ : StackInGroupoids.Hom B C} (e : b₁ = b₂),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q (eqc e) =
        eqc (congrArg (fun k => q.vcomp k) e) := by
    intro A B C q b₁ b₂ e
    subst e
    apply Iso.ext
    exact Bicategory.whiskerLeft_id (B := SchPseudofunctor.{u}) q b₁
  have paste : ∀ {Z W : StackInGroupoids.{u}}
      {g : StackInGroupoids.Hom TF F} {t : StackInGroupoids.Hom TX X}
      {k : StackInGroupoids.Hom Z TF} {l : StackInGroupoids.Hom W TX}
      {v : StackInGroupoids.Hom Z W}
      (x : g.vcomp i = h.vcomp t) (y : k.vcomp h = v.vcomp l),
      pasteSquareCells (eqc x) (eqc y) =
        eqc (show (k.vcomp g).vcomp i = v.vcomp (l.vcomp t) from
          (Category.assoc (obj := StackInGroupoids.{u}) k g i).trans
          ((congrArg (fun z => k.vcomp z) x).trans
          ((Category.assoc (obj := StackInGroupoids.{u}) k h t).symm.trans
          ((congrArg (fun z => z.vcomp t) y).trans
            (Category.assoc (obj := StackInGroupoids.{u}) v l t))))) :=
    by
      intro Z W g t k l v x y
      exact pasteSquareCells_eqToIso x y _
  constructor
  · rw [paste b u₀, paste a₀ u₀, hwl i Hp, hwl i Ha, eqToIso_trans, eqToIso_trans, eqToIso_trans]
  · rw [paste b f₁, paste b f₀, hwl hh H₀₁, eqToIso_trans, eqToIso_trans]
  · rw [paste a₀ f₀, paste b f₂, hwl hh H₀₂, eqToIso_trans, eqToIso_trans]
  · rw [paste a₀ f₂, paste a₀ f₁, hwl hh H₂₁, eqToIso_trans, eqToIso_trans]

/-- An equivariant morphism pulls back derived descent with the prescribed
comparison on the action product. -/
theorem equivariantMorphism_pullbackDescent {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {C M : StackOver S} {i : StackInGroupoids.Hom C.X M.X}
    {a : DmStackGroupAction (G := G) C.X C.toBase}
    {b : DmStackGroupAction (G := G) M.X M.toBase}
    (m : EquivariantDmStackMorphism C.X M.X C.toBase M.toBase i a b)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hU : IsDeligneMumford (groupSchemeActionProduct G C).X)
    (hV : IsDeligneMumford (groupSchemeActionProduct G M).X)
    (hZ : IsDeligneMumford (tripDom (G := G) C.toBase))
    (hW : IsDeligneMumford (tripDom (G := G) M.toBase))
    (K : DerivedCategory.{u + 1} (DifferentialStackModules M.X))
    (D : EquivariantActionGroupoidDescent S G hM b K hV
      (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _)) :
    ∃ E : EquivariantActionGroupoidDescent S G hC a ((dmStackDerivedPullback i hM hC).obj K)
        hU (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _),
      E.descentIso = fixedObstructionDescentIso i m.onProduct
        (groupSchemeActionProjectionPseudofunctor G M) b.smul
        (groupSchemeActionProjectionPseudofunctor G C) a.smul
        (eqc m.onProduct_snd.symm) (eqc m.smul_hom) hM hC hV hU K D.descentIso := by
  obtain ⟨r, d₁, d₂, d₀, _, _⟩ := m.exists_tripleMap
  exact exists_restrictedDerivedDescent hC hM a b hU hV hZ hW i m.onProduct r
    _ _ _ _ _ _ (CoherentActionCells_of_eq m.onProduct_snd.symm m.smul_hom
      m.unitMap_onProduct d₀ d₁ d₂ b.unitMap_snd b.one_smul a.unitMap_snd a.one_smul
      (b.mulWhisker_snd.trans b.faceDrop_snd.symm) D.faceDropAction b.mul_smul.symm
      (a.mulWhisker_snd.trans a.faceDrop_snd.symm)
      (equivariantLinearization_hbq S G a).symm a.mul_smul.symm) K D

end HodgeAtoms

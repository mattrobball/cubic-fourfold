module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_morphism_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.alpha_id
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.alpha_comp

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The canonical site arrows of a diagram of schemes over `U` respect identities and
composition after postcomposition with `u`. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.functor_laws"]
theorem openRestriction_functorLaws (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (C : U.Opens ⥤ Scheme.{u}) (incl : ∀ W, C.obj W ⟶ U)
    (hinc : ∀ {W V} (i : W ⟶ V), C.map i ≫ incl V = incl W)
    (obj : U.Opens → AlgebraicSpaceEtaleObject Y)
    (hV : ∀ W, (obj W).V = AlgSpace.ofScheme.obj (C.obj W))
    (hv : ∀ W, HEq (obj W).v (Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (incl W))) u))
    (m : ∀ {W V}, (W ⟶ V) → (obj W ⟶ obj V))
    (hmφ : ∀ {W V} (i : W ⟶ V), HEq (EtaleSiteHom.φ (m i)) (AlgSpace.ofScheme.map (C.map i)))
    (hmα : ∀ {W V} (i : W ⟶ V) (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ C.obj W),
      HEq ((EtaleSiteHom.α (m i)) B
        (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)).symm x))
        ((u.app ⟨B⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun x => ULift.up.{u + 1} (Discrete.mk x))
            (show x ≫ incl W = (x ≫ C.map i) ≫ incl V from by
              rw [Category.assoc, hinc i]))))) :
    (∀ W, m (𝟙 W) = 𝟙 (obj W)) ∧
      (∀ {W V Z} (i : W ⟶ V) (j : V ⟶ Z), m (i ≫ j) = m i ≫ m j) := by
  have hφ : ∀ {W V} (i : W ⟶ V), EtaleSiteHom.φ (m i) =
      eqToHom (hV W) ≫ AlgSpace.ofScheme.map (C.map i) ≫ eqToHom (hV V).symm :=
    fun i => (conj_eqToHom_iff_heq _ _ (hV _) (hV _)).2 (hmφ i)
  have assemble : ∀ {A B : AlgebraicSpaceEtaleObject Y} (f g : A ⟶ B),
      EtaleSiteHom.φ f = EtaleSiteHom.φ g →
      (∀ (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
        HEq (EtaleSiteHom.α f T x) (EtaleSiteHom.α g T x)) → f = g := by
    intro A B f g hφ hα
    exact EtaleSiteHom.ext_α hφ (fun T x => by
      cases f; cases g
      dsimp at hφ
      subst hφ
      exact heq_of_eq (congrArg Iso.hom (eq_of_heq (hα T x))))
  constructor
  · intro W
    refine assemble _ _ ?_
      (openRestriction_functorLaws_alpha_id Y U u C incl hinc obj hV hv m hmφ hmα W)
    change _ = 𝟙 (obj W).V
    rw [hφ]
    simp
  · intro W V Z i j
    refine assemble _ _ ?_
      (openRestriction_functorLaws_alpha_comp Y U u C incl hinc obj hV hv m hmφ hmα i j)
    change _ = EtaleSiteHom.φ (m i) ≫ EtaleSiteHom.φ (m j)
    rw [hφ, hφ, hφ]
    simp


/-- The functor `U.Opens ⥤ Y_et`, `W ↦ (W, h_W ⟶ h_U ⟶ Y)`, of a representable étale
`u : h_U ⟶ Y`. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor"]
def zariskiRestrictionSiteFunctor (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) :
    U.Opens ⥤ AlgebraicSpaceEtaleObject Y where
  obj := zariskiRestrictionObj Y U u hu
  map := zariskiRestrictionMap Y U u hu
  map_id := (openRestriction_functorLaws Y U u
      (U.restrictFunctor ⋙ Over.forget U) (fun W => W.ι)
      (fun i => Over.w (U.restrictFunctor.map i))
      (zariskiRestrictionObj Y U u hu) (fun _ => rfl) (fun _ => HEq.rfl)
      (zariskiRestrictionMap Y U u hu) (fun _ => HEq.rfl)
      (fun i B x => heq_of_eq (Iso.ext
        (congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
          (Pseudofunctor.StrongTrans.isoApp_hom (zariskiRestrictionMap Y U u hu i).iso ⟨B⟩))))).1
  map_comp := (openRestriction_functorLaws Y U u
      (U.restrictFunctor ⋙ Over.forget U) (fun W => W.ι)
      (fun i => Over.w (U.restrictFunctor.map i))
      (zariskiRestrictionObj Y U u hu) (fun _ => rfl) (fun _ => HEq.rfl)
      (zariskiRestrictionMap Y U u hu) (fun _ => HEq.rfl)
      (fun i B x => heq_of_eq (Iso.ext
        (congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
          (Pseudofunctor.StrongTrans.isoApp_hom (zariskiRestrictionMap Y U u hu i).iso ⟨B⟩))))).2


end HodgeAtoms.Stack

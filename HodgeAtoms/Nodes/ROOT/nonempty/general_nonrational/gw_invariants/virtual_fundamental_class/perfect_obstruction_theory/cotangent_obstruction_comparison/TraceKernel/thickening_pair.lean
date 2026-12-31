module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

local notation "Site" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor (ofAlgSpace X))
local notation "Pairs" j:max => sectionPairFunctor (algebraicSpaceStackMap j)
    (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)

/-- The comparison of a lifted chart is a universal section pair when base
change is an equivalence on the full étale categories. -/
theorem thickeningSectionPair_universal {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (E : Site X' ≌ Site X) (q : ∀ U : Site X', (E.functor.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U)
      (show (E.functor.obj U).V ⟶ X from ⟨homOfStrongTrans (E.functor.obj U).v⟩)
      (show U.V ⟶ X' from ⟨homOfStrongTrans U.v⟩) j)
    (hn : ∀ {U W : Site X'} (f : U ⟶ W),
      IsPullback (EtaleSiteHom.φ (E.functor.map f)) (q U) (q W) f.φ)
    (V : Site X) (U : Site X') (e : E.functor.obj U ≅ V) :
    ∃ p : ((Pairs j).obj U).obj.obj (op V), p.1 = e.inv.φ ≫ q U ∧
      ∀ (W : Site X') (s : ((Pairs j).obj W).obj.obj (op V)),
        ∃ k : U ⟶ W, ((Pairs j).map k).hom.app (op V) p = s := by
  let v (A : Site X) : A.V ⟶ X := ⟨homOfStrongTrans A.v⟩
  let w (B : Site X') : B.V ⟶ X' := ⟨homOfStrongTrans B.v⟩
  have over {A B : Site X} (a : A ⟶ B) : a.φ ≫ v B = v A := by
    ext1
    exact etaleSiteHom_φ_hom_comp a
  have comm : (e.inv.φ ≫ q U) ≫ w U = v V ≫ j := by
    rw [Category.assoc, (hq U).w, ← Category.assoc, over]
  refine ⟨⟨e.inv.φ ≫ q U, eqToIso ?_⟩, rfl, ?_⟩
  · apply strongTrans_eq_of_pt
    intro T x
    exact congrArg (fun a => a.hom.app (op T)
      (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) comm
  intro W s
  have hs : s.1 ≫ w W = v V ≫ j := by
    ext1
    ext T x
    exact hom_eq X'.obj ((s.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
  let a : V.V ⟶ (E.functor.obj W).V := (hq W).lift s.1 (v V) hs
  have ha : a ≫ v (E.functor.obj W) = v V := (hq W).lift_snd _ _ _
  let b : V ⟶ E.functor.obj W := ⟨a, eqToIso (by
    apply strongTrans_eq_of_pt
    intro T x
    exact congrArg (fun t => t.hom.app (op T)
      (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) ha.symm)⟩
  let k := E.functor.preimage (e.hom ≫ b)
  have hk : e.inv ≫ E.functor.map k = b := by
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  have hext : ∀ r t : ((Pairs j).obj W).obj.obj (op V), r.1 = t.1 → r = t := by
    rintro ⟨φ, ε⟩ ⟨ψ, δ⟩ (h : φ = ψ)
    subst ψ
    have hεδ : ε = δ := by
      apply Iso.ext
      ext C x
      exact Subsingleton.elim _ _
    rw [hεδ]
  refine ⟨k, hext _ _ ((sectionPairFunctor_map_fst _ _ _ k V _).trans ?_)⟩
  change (e.inv.φ ≫ q U) ≫ k.φ = s.1
  rw [Category.assoc, ← (hn k).w, ← Category.assoc]
  exact (congrArg (fun m => EtaleSiteHom.φ m ≫ q W) hk).trans ((hq W).lift_fst _ _ _)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_scalar
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import TauCeti.AlgebraicGeometry.Modules.Sections

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Transport a natural family of chart sections across an isomorphism to
a module restricted along the comparison of structure sheaves. -/
@[blueprint "HodgeAtoms.Stack.chartFamily_restrictScalars"]
theorem chartFamily_restrictScalars {X : StackInGroupoids.{0}} {W : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack W) X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    {A : W.Modules} {M : SheafOfModules.{1} (structureSheaf X.toSchPseudofunctor)}
    {C : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (e : M ≅ (SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj C) :
    let G := zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu
    ∀ (a : ∀ U : W.Opens, Γ(A, U) ≃+ M.val.obj (op (G.obj U))),
    (∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(A, V)),
      M.val.map (G.map i).op (a V s) = a U (A.presheaf.map i.op s)) →
    (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(A, U)),
      a U (r • s) = (show (structureSheaf X.toSchPseudofunctor).obj.obj (op (G.obj U))
        from zariskiRestrictionRingHom X.toSchPseudofunctor W u hu (op U) r) • a U s) →
    ∃ b : ∀ U : W.Opens, Γ(A, U) ≃+ C.val.obj (op (G.obj U)),
      (∀ U s, b U s = e.hom.val.app (op (G.obj U)) (a U s)) ∧
      (∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(A, V)),
        C.val.map (G.map i).op (b V s) = b U (A.presheaf.map i.op s)) ∧
      (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(A, U)),
        b U (r • s) = chartRingSection X (G.obj U)
          ((representedGlobalSectionsEvaluation U.toScheme).symm
            (W.restrictFunctorΓ.inv.app (op U) r)) • b U s) := by
  intro G a ha sa
  let d (U : W.Opens) : M.val.obj (op (G.obj U)) ≃+ C.val.obj (op (G.obj U)) :=
    { toFun := e.hom.val.app (op (G.obj U))
      invFun := e.inv.val.app (op (G.obj U))
      left_inv := fun s => ConcreteCategory.congr_hom
        (congrArg (fun f => f.val.app (op (G.obj U))) e.hom_inv_id) s
      right_inv := fun s => by
        have h := congrArg (fun f => f.val.app (op (G.obj U))) e.inv_hom_id
        exact ConcreteCategory.congr_hom h (show ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison X).inv).obj C).val.obj (op (G.obj U)) from s)
      map_add' := fun x y => map_add (e.hom.val.app (op (G.obj U))).hom x y }
  refine ⟨fun U => (a U).trans (d U), fun _ _ => rfl, ?_, ?_⟩
  · intro U V i s
    exact (ConcreteCategory.congr_hom (e.hom.val.naturality (G.map i).op) (a V s)).symm.trans
      (congrArg (d U) (ha i s))
  · intro U r s
    have h := (e.hom.val.app (op (G.obj U))).hom.map_smul
      (show (structureSheaf X.toSchPseudofunctor).obj.obj (op (G.obj U))
        from zariskiRestrictionRingHom X.toSchPseudofunctor W u hu (op U) r) (a U s)
    refine (congrArg (d U) (sa U r s)).trans (h.trans ?_)
    rw [← zariskiRestrictionRingHom_to_chartRingSection W u hu U r]
    rfl

end HodgeAtoms.Stack

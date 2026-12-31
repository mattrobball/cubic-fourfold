module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The unit end of the chart section arrow: for a representable étale chart
`u : W ⟶ X` of a stack in groupoids, the additive sections of the unit module on `W`
identify with those of the unit module on the small étale site of `X` at every open of
`W`, by the chart coefficient ring map, compatibly with restriction and scalar
multiplication. -/
theorem zariskiRestriction_unit_family
    {X : StackInGroupoids.{0}} {W : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack W) X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) :
    let A : W.Modules := SheafOfModules.unit W.ringCatSheaf
    let M : SheafOfModules.{1} (structureSheaf X.toSchPseudofunctor) :=
      SheafOfModules.unit (structureSheaf X.toSchPseudofunctor)
    let G := zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu
    ∃ a : ∀ U : W.Opens, Γ(A, U) ≃+ M.val.obj (op (G.obj U)),
      (∀ (U : W.Opens) (s : Γ(A, U)),
        a U s = zariskiRestrictionRingHom X.toSchPseudofunctor W u hu (op U) s) ∧
      (∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(A, V)),
        M.val.map (G.map i).op (a V s) = a U (A.presheaf.map i.op s)) ∧
      (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(A, U)),
        a U (r • s) =
          (show (structureSheaf X.toSchPseudofunctor).obj.obj (op (G.obj U)) from
            zariskiRestrictionRingHom X.toSchPseudofunctor W u hu (op U) r) • a U s) := by
  intro A M G
  let φ : ∀ U : W.Opens,
      W.ringCatSheaf.obj.obj (op U) →+*
        (structureSheaf X.toSchPseudofunctor).obj.obj (op (G.obj U)) :=
    fun U => zariskiRestrictionRingHom X.toSchPseudofunctor W u hu (op U)
  have hφ : ∀ U : W.Opens, Function.Bijective (φ U) :=
    fun U => zariskiRestrictionRingHom_bijective (Y := X) W u hu U
  let e : ∀ U : W.Opens,
      (W.ringCatSheaf.obj.obj (op U) : Type _) ≃+*
        ((structureSheaf X.toSchPseudofunctor).obj.obj (op (G.obj U)) : Type _) :=
    fun U => RingEquiv.ofBijective (φ U) (hφ U)
  let a : ∀ U : W.Opens, Γ(A, U) ≃+ M.val.obj (op (G.obj U)) :=
    fun U =>
      let g : Γ(A, U) →+ M.val.obj (op (G.obj U)) :=
        AddMonoidHom.mk' (e U) (map_add (e U))
      AddEquiv.ofBijective g (e U).bijective
  have hval : ∀ (U : W.Opens) (s : Γ(A, U)), a U s = φ U s := by
    intro U s
    refine (rfl : a U s = e U s).trans ?_
    exact RingEquiv.ofBijective_apply (φ U) (hφ U) s
  refine ⟨a, hval, ?_, ?_⟩
  · intro U V i s
    rw [hval V s, hval U (A.presheaf.map i.op s)]
    exact zariskiRestrictionRingHom_naturality X.toSchPseudofunctor W u hu (i := i.op) s
  · intro U r s
    rw [hval U (r • s), hval U s]
    have hsmul : r • s =
        (show (W.ringCatSheaf.obj.obj (op U) : Type _) from r) *
        (show (W.ringCatSheaf.obj.obj (op U) : Type _) from s) := rfl
    rw [hsmul, map_mul]
    rfl

end HodgeAtoms.Stack

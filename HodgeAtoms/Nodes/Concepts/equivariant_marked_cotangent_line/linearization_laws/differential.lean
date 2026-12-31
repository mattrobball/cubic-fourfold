module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.pullback_comparison
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

private theorem vcomp_assoc {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
    (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D) :
    (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
  Category.assoc (obj := StackInGroupoids.{u}) a b c

/-- The relative differentials of a morphism of Deligne–Mumford stacks. -/
local notation "Ω[" p ", " hX ", " hY "]" =>
  Sigma.fst (sheafDifferentialPair (Sheaf.RingedToposMorphism.structureMap
    (inducedEtaleRingedToposMorphism p hX hY)))

/-- The composite of a pulled-back differential with a differential. -/
private def compositeDifferential {T E C : StackInGroupoids.{u}} (hT : IsDeligneMumford T)
    (hE : IsDeligneMumford E) (hC : IsDeligneMumford C) (k : StackInGroupoids.Hom T E)
    (p : StackInGroupoids.Hom E C)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing E.toSchPseudofunctor))}
    {P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
    (dp : (dmModulePullback p hC hE).obj M ⟶ N) (dk : (dmModulePullback k hE hT).obj N ⟶ P) :
    (dmModulePullback (k ≫ₛ p) hC hT).obj M ⟶ P :=
  (dmModulePullbackComp k p hT hE hC).inv.app M ≫ (dmModulePullback k hE hT).map dp ≫ dk

/-- Pulling back an isomorphism which carries one differential to another carries the composite
differentials to one another. -/
private theorem pullbackHom_comp_compositeDifferential {T E C : StackInGroupoids.{u}}
    (hT : IsDeligneMumford T) (hE : IsDeligneMumford E) (hC : IsDeligneMumford C)
    (k : StackInGroupoids.Hom T E) {p a : StackInGroupoids.Hom E C}
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing E.toSchPseudofunctor))}
    {P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
    (dp : (dmModulePullback p hC hE).obj M ⟶ N) (da : (dmModulePullback a hC hE).obj M ⟶ N)
    (θ : (dmModulePullback a hC hE).obj M ⟶ (dmModulePullback p hC hE).obj M)
    (hθ : θ ≫ dp = da) (dk : (dmModulePullback k hE hT).obj N ⟶ P) :
    dmModulePullbackHom k hT hE hC θ ≫ compositeDifferential hT hE hC k p dp dk =
      compositeDifferential hT hE hC k a da dk :=
  dmModulePullbackHom_comp_composite hT hE hC k dp da θ hθ dk

/-- The differential of a square which commutes up to a 2-isomorphism depends only on the
square. -/
private theorem differential_heq {X C T₀ T : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hC : IsDeligneMumford C) (hT₀ : IsDeligneMumford T₀) (hT : IsDeligneMumford T)
    (π : StackInGroupoids.Hom C X) (πT : StackInGroupoids.Hom T T₀)
    {q q' : StackInGroupoids.Hom T C} (f : StackInGroupoids.Hom T₀ X)
    (hq : q ≫ₛ π = πT ≫ₛ f) (hqq : q = q')
    {d : (dmModulePullback q hC hT).obj Ω[π, hX, hC] ⟶ Ω[πT, hT₀, hT]}
    {d' : (dmModulePullback q' hC hT).obj Ω[π, hX, hC] ⟶ Ω[πT, hT₀, hT]}
    (hd : DmRelativeDifferentialOnSections hX hC hT₀ hT π πT q d)
    (hd' : DmRelativeDifferentialOnSections hX hC hT₀ hT π πT q' d') : HEq d d' := by
  subst hqq
  exact heq_of_eq ((dmRelativeDifferentialOnSquare hX hC hT₀ hT π πT q f
    (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := T.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) _ _ hq)).unique hd hd')

variable {X C D E : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hC : IsDeligneMumford C)
  (hD : IsDeligneMumford D) (hE : IsDeligneMumford E) {π : StackInGroupoids.Hom C X}
  {πE : StackInGroupoids.Hom E D} {p a : StackInGroupoids.Hom E C}
  {p₀ a₀ : StackInGroupoids.Hom D X} (hp : p ≫ₛ π = πE ≫ₛ p₀) (ha : a ≫ₛ π = πE ≫ₛ a₀)
  {dp : (dmModulePullback p hC hE).obj Ω[π, hX, hC] ⟶ Ω[πE, hD, hE]}
  {da : (dmModulePullback a hC hE).obj Ω[π, hX, hC] ⟶ Ω[πE, hD, hE]}
  (hdp : DmRelativeDifferentialOnSections hX hC hD hE π πE p dp)
  (hda : DmRelativeDifferentialOnSections hX hC hD hE π πE a da)

include hp in
private theorem square_comp {T₀ T : StackInGroupoids.{u}} {πT : StackInGroupoids.Hom T T₀}
    {k : StackInGroupoids.Hom T E} {k₀ : StackInGroupoids.Hom T₀ D}
    (hk : k ≫ₛ πE = πT ≫ₛ k₀) : (k ≫ₛ p) ≫ₛ π = πT ≫ₛ (k₀ ≫ₛ p₀) :=
  (vcomp_assoc _ _ _).trans ((congrArg (k ≫ₛ ·) hp).trans ((vcomp_assoc _ _ _).symm.trans
    ((congrArg (· ≫ₛ p₀) hk).trans (vcomp_assoc _ _ _))))

private theorem exists_differential {T₀ T : StackInGroupoids.{u}} (hT₀ : IsDeligneMumford T₀)
    (hT : IsDeligneMumford T) {πT : StackInGroupoids.Hom T T₀}
    {k : StackInGroupoids.Hom T E} {k₀ : StackInGroupoids.Hom T₀ D}
    (hk : k ≫ₛ πE = πT ≫ₛ k₀) :
    ∃ dk, DmRelativeDifferentialOnSections hD hE hT₀ hT πE πT k dk :=
  (dmRelativeDifferentialOnSquare hD hE hT₀ hT πE πT k k₀
    (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := T.toSchPseudofunctor)
      (G := D.toSchPseudofunctor)) _ _ hk)).exists

include hp ha hdp hda in
/-- The comparison of the relative differentials along two maps `p` and `a` pulls back to the
identity along a common section, when the relative differential of that section is a
monomorphism. -/
theorem relativeDifferentialComparison_unit {w : StackInGroupoids.Hom C E}
    {w₀ : StackInGroupoids.Hom X D} (hw : w ≫ₛ πE = π ≫ₛ w₀)
    (hwp : w ≫ₛ p = Pseudofunctor.StrongTrans.id C.toSchPseudofunctor)
    (hwa : w ≫ₛ a = Pseudofunctor.StrongTrans.id C.toSchPseudofunctor)
    {i : (dmModulePullback (Pseudofunctor.StrongTrans.id C.toSchPseudofunctor) hC hC).obj
      Ω[π, hX, hC] ⟶ Ω[π, hX, hC]}
    (hi : DmRelativeDifferentialOnSections hX hC hX hC π π
      (Pseudofunctor.StrongTrans.id C.toSchPseudofunctor) i) [Mono i]
    (θ : (dmModulePullback p hC hE).obj Ω[π, hX, hC] ⟶
      (dmModulePullback a hC hE).obj Ω[π, hX, hC]) (hθ : θ ≫ da = dp) :
    HEq (dmModulePullbackHom w hC hE hC θ)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id C.toSchPseudofunctor) hC hC).obj
        Ω[π, hX, hC])) := by
  refine (exists_differential hD hE hX hC hw).elim fun dw hdw => ?_
  exact heq_id_of_mono
    (pullbackHom_comp_compositeDifferential hC hE hC w da dp θ hθ dw)
    (congrArg (fun k => (dmModulePullback k hC hC).obj Ω[π, hX, hC]) hwp)
    (congrArg (fun k => (dmModulePullback k hC hC).obj Ω[π, hX, hC]) hwa)
    (differential_heq hX hC hX hC π π _ (square_comp hp hw) hwp
      (dmRelativeDifferentialChainRule hX hD hX hC hE hC π πE π w p hdw hdp) hi)
    (differential_heq hX hC hX hC π π _ (square_comp ha hw) hwa
      (dmRelativeDifferentialChainRule hX hD hX hC hE hC π πE π w a hdw hda) hi)

include hp ha hdp hda in
/-- The comparison of the relative differentials along two maps `p` and `a` satisfies the cocycle
condition for three maps `m`, `b`, `r`, when the relative differential of `r ≫ p` is a
monomorphism. -/
theorem relativeDifferentialComparison_cocycle {T₀ T : StackInGroupoids.{u}}
    (hT₀ : IsDeligneMumford T₀) (hT : IsDeligneMumford T) {πT : StackInGroupoids.Hom T T₀}
    {m b r : StackInGroupoids.Hom T E} {m₀ b₀ r₀ : StackInGroupoids.Hom T₀ D}
    (hm : m ≫ₛ πE = πT ≫ₛ m₀) (hb : b ≫ₛ πE = πT ≫ₛ b₀) (hr : r ≫ₛ πE = πT ≫ₛ r₀)
    (c₁ : m ≫ₛ p = r ≫ₛ p) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ p = r ≫ₛ a)
    {i : (dmModulePullback (r ≫ₛ p) hC hT).obj Ω[π, hX, hC] ⟶ Ω[πT, hT₀, hT]}
    (hi : DmRelativeDifferentialOnSections hX hC hT₀ hT π πT (r ≫ₛ p) i) [Mono i]
    (θ : (dmModulePullback a hC hE).obj Ω[π, hX, hC] ⟶
      (dmModulePullback p hC hE).obj Ω[π, hX, hC]) (hθ : θ ≫ dp = da) :
    HEq (dmModulePullbackHom m hT hE hC θ)
      (dmModulePullbackHom b hT hE hC θ ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hC hT).obj Ω[π, hX, hC]) c₃) ≫
          dmModulePullbackHom r hT hE hC θ) := by
  refine (exists_differential hD hE hT₀ hT hm).elim fun dm hdm => ?_
  refine (exists_differential hD hE hT₀ hT hb).elim fun db hdb => ?_
  refine (exists_differential hD hE hT₀ hT hr).elim fun dr hdr => ?_
  have hir := differential_heq hX hC hT₀ hT π πT _ (square_comp hp hr) rfl
    (dmRelativeDifferentialChainRule hT₀ hD hX hT hE hC πT πE π r p hdr hdp) hi
  have : Mono (compositeDifferential hT hE hC r p dp dr) := by
    have e : compositeDifferential hT hE hC r p dp dr = i := eq_of_heq hir
    rw [e]
    infer_instance
  exact cocycle_of_mono
    (pullbackHom_comp_compositeDifferential hT hE hC m dp da θ hθ dm)
    (pullbackHom_comp_compositeDifferential hT hE hC b dp da θ hθ db)
    (pullbackHom_comp_compositeDifferential hT hE hC r dp da θ hθ dr)
    (congrArg (fun k => (dmModulePullback k hC hT).obj Ω[π, hX, hC]) c₂)
    (congrArg (fun k => (dmModulePullback k hC hT).obj Ω[π, hX, hC]) c₁) _
    (differential_heq hX hC hT₀ hT π πT _ (square_comp ha hm) c₂
      (dmRelativeDifferentialChainRule hT₀ hD hX hT hE hC πT πE π m a hdm hda)
      (dmRelativeDifferentialChainRule hT₀ hD hX hT hE hC πT πE π b a hdb hda))
    (differential_heq hX hC hT₀ hT π πT _ (square_comp hp hm) c₁
      (dmRelativeDifferentialChainRule hT₀ hD hX hT hE hC πT πE π m p hdm hdp)
      (dmRelativeDifferentialChainRule hT₀ hD hX hT hE hC πT πE π r p hdr hdp))
    (differential_heq hX hC hT₀ hT π πT _ (square_comp hp hb) c₃
      (dmRelativeDifferentialChainRule hT₀ hD hX hT hE hC πT πE π b p hdb hdp)
      (dmRelativeDifferentialChainRule hT₀ hD hX hT hE hC πT πE π r a hdr hda))

end HodgeAtoms

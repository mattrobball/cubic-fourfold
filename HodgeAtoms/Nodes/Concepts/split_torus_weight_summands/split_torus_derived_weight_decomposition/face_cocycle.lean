module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.face_scalars
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq

public section
open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

namespace HodgeAtoms
universe u

local notation "L(" p "," hX "," hD ")" => dmModulePullback p hX hD
local notation "scal(" a "," N ")" => Iso.inv (λ_ N) ≫ (a ▷ N) ≫ Iso.hom (λ_ N)

/-- For an action equal to projection, multiplicative face scalars on a
detecting family suffice for the cocycle law of a linearization. -/
theorem twoTermCocycleLaw_of_scalar_faces {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (act : DmStackGroupAction (S := S) (G := G) X toBase)
    (hD : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X}
    (hp : p = groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
    (hs : act.smul = p)
    {m b r : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (hm : m = act.mulWhisker) (hb : b = act.assoc ≫ₛ act.actWhisker)
    (hr' : r = act.faceDrop)
    {H : DifferentialStackModules X}
    (l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hD).obj H ≅
      (dmModulePullback act.smul hX hD).obj H)
    (α : L(p,hX,hD).obj H ≅ L(p,hX,hD).obj H)
    (hi : HEq l.inv α.inv)
    {I : Type*} (e : I → (H ⟶ H))
    (s : I → (𝟙_ (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X) ⟶ 𝟙_ (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)))
    (a c : I → (𝟙_ (DifferentialStackModules (tripDom (G := G) toBase)) ⟶ 𝟙_ (DifferentialStackModules (tripDom (G := G) toBase))))
    (ha : ∀ i, α.hom ≫ L(p,hX,hD).map (e i) =
      L(p,hX,hD).map (e i) ≫ scal(s i,L(p,hX,hD).obj H))
    (hd : ∀ f g : L(r,hD,hT).obj (L(p,hX,hD).obj H) ⟶ L(r,hD,hT).obj (L(p,hX,hD).obj H),
      (∀ i, f ≫ L(r,hD,hT).map (L(p,hX,hD).map (e i)) =
        g ≫ L(r,hD,hT).map (L(p,hX,hD).map (e i))) → f = g)
    (hr : ∀ i, L(r,hD,hT).map (scal(s i,L(p,hX,hD).obj H)) =
      scal(a i,L(r,hD,hT).obj (L(p,hX,hD).obj H)))
    (hB : ∀ i, L(b,hD,hT).map (scal(s i,L(p,hX,hD).obj H)) =
      scal(c i,L(b,hD,hT).obj (L(p,hX,hD).obj H)))
    (hM : ∀ i, L(m,hD,hT).map (scal(s i,L(p,hX,hD).obj H)) =
      scal(a i ≫ c i,L(m,hD,hT).obj (L(p,hX,hD).obj H))) :
    twoTermCocycleLaw S G hX act hD hT l := by
  have hmb : m ≫ₛ p = b ≫ₛ p := by
    rw [hm, hb, ← hs]
    exact act.mul_smul
  have hbr : b ≫ₛ p = r ≫ₛ p := by
    rw [hb, hr', hp]
    exact (equivariantLinearization_hbq S G act).trans
      (congrArg (fun k => act.faceDrop ≫ₛ k) (hs.trans hp))
  exact twoTermCocycleLaw_of_pullbackHom_heq hX act hD hT l hm hb hr' hs.symm hp hbr
    hi (pullbackHom_inverse_cocycle_of_scalars hT hD hX p m b r hmb hbr α e s a c ha hd hr hB hM)

end HodgeAtoms
